module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage60Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage63Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 63 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage63Areas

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
local notation "facts" => Context22.facts

theorem previous60 (hg : AllHold (SFact.Holds W) Context22.given) :
    AllHold (SFact.Holds W) Context19.given := by
  have hn : Context19.given.all (Context22.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound30 S ht (previous60 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound46 S ht (previous60 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound48 S ht (previous60 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(4582140283/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,9) false false [((1),[5,12]),
    ((-1),[0,12])] (4582140283/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound72 S ht (previous60 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound75 S ht (previous60 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound80 S ht (previous60 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound84 S ht (previous60 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound104 S ht (previous60 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound116 S ht (previous60 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (440215175497/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound151 S ht (previous60 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound160 S ht (previous60 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (130341137577/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (76672908651/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound196 S ht (previous60 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound198 S ht (previous60 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(9547/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound200 S ht (previous60 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage60Areas.bound207 S ht (previous60 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given)
    (hbox : Box.Holds Stage63Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(9547/100000)⟩,
    ⟨areaIndex (4,6,8),true,(137403/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,6),true,(120273/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(820897/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(51363/500000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,7),true,(301201/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(51363/500000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),false,(541239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(4582140283/6250000000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(323403/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(21803/25000)⟩,
    ⟨areaIndex (0,3,4),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,9) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def terms1 : SignedPoly := [((-1),[(3,5,8),
    (2,3,8)]),
    ((1023/1000),[(3,5,8)]),
    ((-1023/1000),[(2,5,8)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 5) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms2 : SignedPoly := [((1),[(3,5,8),
    (3,7,8)]),
    ((1023/1000),[(3,5,8)]),
    ((1023/1000),[(5,7,8)])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 5) (c := 0) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation3 : Relation := .affine (0,4,6,9)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,2,5,6)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,3,5,6)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,5,6,7)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (3,6,8,9)
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def terms9 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .affine (0,3,8,9)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def terms11 : SignedPoly := [((1),[(0,3,8),
    (2,3,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,2,8)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((-1),[(0,3,8),
    (3,7,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,7,8)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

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
    clause12]

def steps0 : List Step := [.regular ⟨.polynomial 0,[52,
    6,
    44],⟨areaIndex (0,4,9),true,(28147/100000)⟩⟩,
    .support 1 ⟨areaIndex (3,5,8),areaIndex (2,3,8),areaIndex (2,5,8),(1023/1000)⟩ [18,
    29] ⟨areaIndex (2,5,8),true,(158941/1000000)⟩,
    .support 2 ⟨areaIndex (3,5,8),areaIndex (3,7,8),areaIndex (5,7,8),(1023/1000)⟩ [19,
    16] ⟨areaIndex (5,7,8),true,(48839/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[60,
    27,
    51,
    59,
    2,
    28,
    12],⟨areaIndex (4,6,9),true,(117101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[50,
    6,
    48,
    52,
    66,
    45,
    42],⟨areaIndex (1,2,6),true,(30161/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[51,
    7,
    49,
    53,
    66,
    42,
    40],⟨areaIndex (1,3,6),true,(11941/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[52,
    8,
    50,
    54,
    66,
    39,
    37],⟨areaIndex (1,6,7),true,(30161/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[28,
    12,
    19,
    27,
    37,
    34,
    5],⟨areaIndex (2,5,9),true,(52381/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (1,6,7),true,(30161/250000)⟩,
    ⟨areaIndex (1,3,6),true,(11941/100000)⟩,
    ⟨areaIndex (1,2,6),true,(30161/250000)⟩,
    ⟨areaIndex (4,6,9),true,(117101/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (2,5,8),true,(158941/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(28147/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[29,
    13,
    20,
    28,
    26,
    19,
    5],⟨areaIndex (5,7,9),true,(55629/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,8,false⟩,[30,
    14,
    21,
    29,
    25,
    19],⟨areaIndex (5,8,9),false,(358807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,0,5,false⟩,[26,
    11,
    22,
    25,
    64,
    57],⟨areaIndex (0,5,9),false,(366571/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[27,
    12,
    23,
    26,
    53,
    52,
    50],⟨areaIndex (1,2,9),true,(63089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[28,
    13,
    24,
    27,
    48,
    45,
    44],⟨areaIndex (1,7,9),true,(63089/500000)⟩⟩,
    .regular ⟨.polynomial 3,[65,
    57,
    9],⟨areaIndex (0,4,9),true,(303101/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[48,
    9,
    38],⟨areaIndex (1,2,5),true,(76661/250000)⟩⟩,
    .regular ⟨.polynomial 5,[49,
    9,
    34],⟨areaIndex (1,3,5),true,(30541/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,3,5),true,(30541/100000)⟩,
    ⟨areaIndex (1,2,5),true,(76661/250000)⟩,
    ⟨areaIndex (0,4,9),true,(303101/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(63089/500000)⟩,
    ⟨areaIndex (1,2,9),true,(63089/500000)⟩,
    ⟨areaIndex (0,5,9),false,(366571/500000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 6,[50,
    9,
    19],⟨areaIndex (1,5,7),true,(76661/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[74,
    41,
    65,
    73,
    3,
    42,
    26],⟨areaIndex (4,6,9),true,(119867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[7,
    20,
    62,
    66,
    80,
    3,
    6],⟨areaIndex (1,2,6),true,(124309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[8,
    21,
    63,
    67,
    80,
    3,
    54],⟨areaIndex (1,3,6),true,(14993/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[9,
    22,
    64,
    68,
    80,
    3,
    7],⟨areaIndex (1,6,7),true,(124309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[37,
    22,
    33,
    36,
    63,
    6,
    60],⟨areaIndex (1,2,9),true,(25409/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[38,
    23,
    34,
    37,
    58,
    5,
    54],⟨areaIndex (1,7,9),true,(25409/200000)⟩⟩,
    .regular ⟨.polynomial 3,[75,
    67,
    5],⟨areaIndex (0,4,9),true,(305867/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,9),true,(305867/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(25409/200000)⟩,
    ⟨areaIndex (1,2,9),true,(25409/200000)⟩,
    ⟨areaIndex (1,6,7),true,(124309/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(14993/125000)⟩,
    ⟨areaIndex (1,2,6),true,(124309/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(119867/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(76661/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 4,[58,
    5,
    48],⟨areaIndex (1,2,5),true,(310309/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[59,
    5,
    44],⟨areaIndex (1,3,5),true,(38243/125000)⟩⟩,
    .regular ⟨.polynomial 6,[60,
    5,
    29],⟨areaIndex (1,5,7),true,(310309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[84,
    51,
    75,
    83,
    3,
    52,
    36],⟨areaIndex (4,6,9),true,(120221/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[17,
    30,
    72,
    76,
    90,
    3,
    6],⟨areaIndex (1,2,6),true,(31221/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[18,
    31,
    73,
    77,
    90,
    3,
    64],⟨areaIndex (1,3,6),true,(30003/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[19,
    32,
    74,
    78,
    90,
    3,
    7],⟨areaIndex (1,6,7),true,(31221/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[47,
    32,
    43,
    46,
    73,
    6,
    70],⟨areaIndex (1,2,9),true,(127629/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,9),true,(127629/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(31221/250000)⟩,
    ⟨areaIndex (1,3,6),true,(30003/250000)⟩,
    ⟨areaIndex (1,2,6),true,(31221/250000)⟩,
    ⟨areaIndex (4,6,9),true,(120221/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(310309/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(38243/125000)⟩,
    ⟨areaIndex (1,2,5),true,(310309/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[48,
    33,
    44,
    47,
    68,
    5,
    64],⟨areaIndex (1,7,9),true,(127629/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[85,
    77,
    5],⟨areaIndex (0,4,9),true,(306221/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[68,
    5,
    58],⟨areaIndex (1,2,5),true,(77721/250000)⟩⟩,
    .regular ⟨.polynomial 5,[69,
    5,
    54],⟨areaIndex (1,3,5),true,(76503/250000)⟩⟩,
    .regular ⟨.polynomial 6,[70,
    5,
    39],⟨areaIndex (1,5,7),true,(77721/250000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    49,
    80,
    57,
    41],⟨areaIndex (0,3,9),true,(110707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[95,
    62,
    86,
    94,
    4,
    63,
    47],⟨areaIndex (4,6,9),true,(60133/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[89,
    47,
    84,
    91,
    1,
    59,
    52],⟨areaIndex (3,6,9),true,(95441/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,9),true,(95441/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(60133/500000)⟩,
    ⟨areaIndex (0,3,9),true,(110707/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(77721/250000)⟩,
    ⟨areaIndex (1,3,5),true,(76503/250000)⟩,
    ⟨areaIndex (1,2,5),true,(77721/250000)⟩,
    ⟨areaIndex (0,4,9),true,(306221/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(127629/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[29,
    42,
    84,
    88,
    102,
    5,
    8],⟨areaIndex (1,2,6),true,(125031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[30,
    43,
    85,
    89,
    102,
    5,
    76],⟨areaIndex (1,3,6),true,(6001/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[31,
    44,
    86,
    90,
    102,
    5,
    9],⟨areaIndex (1,6,7),true,(125031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[59,
    44,
    55,
    58,
    85,
    8,
    82],⟨areaIndex (1,2,9),true,(127721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[60,
    45,
    56,
    59,
    80,
    7,
    76],⟨areaIndex (1,7,9),true,(127721/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[97,
    89,
    6],⟨areaIndex (0,4,9),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 4,[80,
    5,
    70],⟨areaIndex (1,2,5),true,(311031/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[81,
    5,
    66],⟨areaIndex (1,3,5),true,(15301/50000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,3,5),true,(15301/50000)⟩,
    ⟨areaIndex (1,2,5),true,(311031/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(153133/500000)⟩,
    ⟨areaIndex (1,7,9),true,(127721/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(127721/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(125031/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(6001/50000)⟩,
    ⟨areaIndex (1,2,6),true,(125031/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 6,[82,
    5,
    51],⟨areaIndex (1,5,7),true,(311031/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[61,
    9,
    49],⟨areaIndex (3,6,8),true,(281441/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[4,
    62,
    93,
    70,
    54],⟨areaIndex (0,3,9),true,(346/3125)⟩⟩,
    .support 9 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [1,
    79] ⟨areaIndex (2,6,8),true,(160331/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[109,
    76,
    100,
    108,
    6,
    77,
    61],⟨areaIndex (4,6,9),true,(7517/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[42,
    55,
    97,
    101,
    115,
    6,
    9],⟨areaIndex (1,2,6),true,(125061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[43,
    56,
    98,
    102,
    115,
    6,
    89],⟨areaIndex (1,3,6),true,(120021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[44,
    57,
    99,
    103,
    115,
    6,
    10],⟨areaIndex (1,6,7),true,(125061/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7),true,(125061/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(120021/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(125061/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(7517/62500)⟩,
    ⟨areaIndex (2,6,8),true,(160331/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(346/3125)⟩,
    ⟨areaIndex (3,6,8),true,(281441/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(311031/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[77,
    61,
    68,
    76,
    85,
    82,
    4],⟨areaIndex (2,6,9),true,(10501/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[73,
    58,
    69,
    72,
    99,
    10,
    96],⟨areaIndex (1,2,9),true,(1996/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[74,
    59,
    70,
    73,
    94,
    9,
    90],⟨areaIndex (1,7,9),true,(1996/15625)⟩⟩,
    .regular ⟨.polynomial 10,[102,
    8,
    71],⟨areaIndex (0,3,8),true,(3709/12500)⟩⟩,
    .regular ⟨.polynomial 3,[112,
    104,
    7],⟨areaIndex (0,4,9),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 4,[95,
    7,
    85],⟨areaIndex (1,2,5),true,(311061/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[96,
    7,
    81],⟨areaIndex (1,3,5),true,(306021/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[97,
    7,
    66],⟨areaIndex (1,5,7),true,(311061/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,5,7),true,(311061/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(306021/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(311061/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(9571/31250)⟩,
    ⟨areaIndex (0,3,8),true,(3709/12500)⟩,
    ⟨areaIndex (1,7,9),true,(1996/15625)⟩,
    ⟨areaIndex (1,2,9),true,(1996/15625)⟩,
    ⟨areaIndex (2,6,9),true,(10501/100000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 7,[3,
    76,
    107,
    84,
    68],⟨areaIndex (0,3,9),true,(55361/500000)⟩⟩,
    .support 11 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [5,
    93] ⟨areaIndex (0,2,8),true,(42259/250000)⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (3,7,8),areaIndex (0,7,8),(1023/1000)⟩ [6,
    80] ⟨areaIndex (0,7,8),true,(51941/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[124,
    91,
    115,
    123,
    6,
    92,
    76],⟨areaIndex (4,6,9),true,(120273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[118,
    76,
    113,
    120,
    3,
    88,
    81],⟨areaIndex (3,6,9),true,(23861/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[58,
    71,
    113,
    117,
    131,
    7,
    11],⟨areaIndex (1,2,6),true,(31267/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[59,
    72,
    114,
    118,
    130,
    6,
    11],⟨areaIndex (1,6,7),true,(31267/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[92,
    76,
    83,
    91,
    130,
    129,
    5],⟨areaIndex (0,2,9),true,(139741/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,9),true,(139741/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(31267/250000)⟩,
    ⟨areaIndex (1,2,6),true,(31267/250000)⟩,
    ⟨areaIndex (3,6,9),true,(23861/250000)⟩,
    ⟨areaIndex (4,6,9),true,(120273/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(51941/250000)⟩,
    ⟨areaIndex (0,2,8),true,(42259/250000)⟩,
    ⟨areaIndex (0,3,9),true,(55361/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[93,
    77,
    84,
    92,
    125,
    123,
    5],⟨areaIndex (0,7,9),true,(75757/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[89,
    74,
    85,
    88,
    115,
    11,
    112],⟨areaIndex (1,2,9),true,(127749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[90,
    75,
    86,
    89,
    110,
    10,
    106],⟨areaIndex (1,7,9),true,(127749/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[118,
    10,
    87],⟨areaIndex (0,3,8),true,(148361/500000)⟩⟩,
    .regular ⟨.polynomial 3,[128,
    120,
    8],⟨areaIndex (0,4,9),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[111,
    7,
    101],⟨areaIndex (1,2,5),true,(77767/250000)⟩⟩,
    .regular ⟨.polynomial 6,[112,
    7,
    81],⟨areaIndex (1,5,7),true,(77767/250000)⟩⟩,
    .regular ⟨.polynomial 8,[91,
    10,
    79],⟨areaIndex (3,6,8),true,(70361/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,8),true,(70361/250000)⟩,
    ⟨areaIndex (1,5,7),true,(77767/250000)⟩,
    ⟨areaIndex (1,2,5),true,(77767/250000)⟩,
    ⟨areaIndex (0,4,9),true,(306273/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(148361/500000)⟩,
    ⟨areaIndex (1,7,9),true,(127749/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(127749/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(75757/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[69,
    82,
    124,
    128,
    142,
    2,
    6],⟨areaIndex (1,2,6),true,(12507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[70,
    83,
    125,
    129,
    141,
    2,
    6],⟨areaIndex (1,6,7),true,(12507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[98,
    83,
    94,
    97,
    124,
    4,
    121],⟨areaIndex (1,2,9),true,(511/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[99,
    84,
    95,
    98,
    119,
    4,
    115],⟨areaIndex (1,7,9),true,(511/4000)⟩⟩,
    .regular ⟨.polynomial 4,[118,
    3,
    108],⟨areaIndex (1,2,5),true,(31107/100000)⟩⟩,
    .regular ⟨.polynomial 6,[119,
    3,
    88],⟨areaIndex (1,5,7),true,(31107/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,5,7),true,(31107/100000)⟩,
    ⟨areaIndex (1,2,5),true,(31107/100000)⟩,
    ⟨areaIndex (1,7,9),true,(511/4000)⟩,
    ⟨areaIndex (1,2,9),true,(511/4000)⟩,
    ⟨areaIndex (1,6,7),true,(12507/100000)⟩,
    ⟨areaIndex (1,2,6),true,(12507/100000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def bounds : List Endpoint := state10

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage63Coordinates.final_holds S ht hg
  have hs := Context22.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed62 S ht hg hbox hs,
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
  exact h11

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound157 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound166 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound202 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound204 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound277 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound279 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound280 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound283 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,5,9),false,(366571/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound401 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (2,6,9),true,(10501/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound408 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,3,5),true,(306021/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound418 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (4,6,9),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound423 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,2,9),true,(139741/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound424 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,7,9),true,(75757/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound428 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,3,8),true,(148361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound429 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (0,4,9),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound432 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (3,6,8),true,(70361/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound440 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,2,9),true,(511/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound441 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,7,9),true,(511/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound442 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,2,5),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound443 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context22.given) :
    (⟨areaIndex (1,5,7),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage63Areas
