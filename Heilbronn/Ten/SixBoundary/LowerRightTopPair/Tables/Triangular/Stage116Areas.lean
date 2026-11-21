module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage91Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage116Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 116 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage116Areas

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
local notation "facts" => Context43.facts

theorem previous91 (hg : AllHold (SFact.Holds W) Context43.given) :
    AllHold (SFact.Holds W) Context32.given := by
  have hn : Context32.given.all (Context43.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(25007/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound30 S ht (previous91 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (210338265343/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(279909/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (279909/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(158941/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound130 S ht (previous91 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (287161633023/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),false,(317010009147/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,7) true false [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8])] (317010009147/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(13097/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound166 S ht (previous91 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound181 S ht (previous91 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound196 S ht (previous91 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (4869503823/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound201 S ht (previous91 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given)
    (hbox : Box.Holds Stage116Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(104989/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage91Areas.bound212 S ht (previous91 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),true,(104989/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),true,(13097/125000)⟩,
    ⟨areaIndex (3,5,7),false,(317010009147/500000000000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(158941/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(279/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,7),false,(279909/500000)⟩,
    ⟨areaIndex (0,3,7),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(21803/25000)⟩,
    ⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩,
    ⟨areaIndex (0,3,4),true,(25007/250000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,3,7) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,7,8) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,3,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,4,6,7)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,6,7,8)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,2,5,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7,
    clause8]

def steps0 : List Step := [.regular ⟨.polynomial 0,[36,
    38,
    27],⟨areaIndex (3,6,7),false,(186909/500000)⟩⟩,
    .regular ⟨.polynomial 1,[28,
    1,
    27],⟨areaIndex (0,7,8),true,(290989/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[43,
    11,
    39,
    15,
    37],⟨areaIndex (3,4,7),true,(24777/200000)⟩⟩,
    .regular ⟨.polynomial 3,[36,
    16,
    34,
    0,
    7],⟨areaIndex (0,3,4),true,(14337/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[48,
    23,
    38,
    46,
    41,
    25,
    1],⟨areaIndex (3,6,7),true,(118403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[49,
    24,
    39,
    47,
    3,
    20,
    10],⟨areaIndex (6,7,8),true,(128179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[49,
    22,
    36,
    48,
    39,
    24,
    13],⟨areaIndex (4,6,7),true,(23357/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,3,4,true⟩,[43,
    2,
    34,
    45,
    47,
    21],⟨areaIndex (3,4,6),false,(657223/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6),false,(657223/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(23357/200000)⟩,
    ⟨areaIndex (6,7,8),true,(128179/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(118403/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(14337/125000)⟩,
    ⟨areaIndex (3,4,7),true,(24777/200000)⟩,
    ⟨areaIndex (0,7,8),true,(290989/1000000)⟩,
    ⟨areaIndex (3,6,7),false,(186909/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,7,3),6,3,5,true⟩,[44,
    3,
    35,
    46,
    47,
    19],⟨areaIndex (3,5,6),false,(137537/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,5,7,false⟩,[45,
    4,
    36,
    47,
    38,
    21],⟨areaIndex (5,6,7),false,(141727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,7,8,true⟩,[46,
    5,
    37,
    48,
    35,
    19],⟨areaIndex (6,7,8),false,(141727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,5,8,false⟩,[43,
    4,
    38,
    45,
    39,
    17,
    12],⟨areaIndex (5,6,8),false,(769203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[41,
    14,
    39,
    42,
    58,
    36,
    35],⟨areaIndex (1,2,6),true,(56417/500000)⟩⟩,
    .regular ⟨.polynomial 4,[51,
    40,
    8],⟨areaIndex (0,3,7),true,(304403/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[48,
    41,
    7],⟨areaIndex (0,4,7),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 6,[42,
    41,
    9],⟨areaIndex (0,7,8),true,(314179/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,7,8),true,(314179/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(60557/200000)⟩,
    ⟨areaIndex (0,3,7),true,(304403/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(56417/500000)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (5,6,7),false,(141727/250000)⟩,
    ⟨areaIndex (3,5,6),false,(137537/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 7,[38,
    3,
    32],⟨areaIndex (1,2,5),true,(149417/500000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    26,
    3,
    30,
    52],⟨areaIndex (3,4,7),true,(1359/10000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    31,
    49,
    0,
    22],⟨areaIndex (0,3,4),true,(124647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[63,
    38,
    53,
    61,
    5,
    40,
    1],⟨areaIndex (3,6,7),true,(61393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[64,
    39,
    54,
    62,
    4,
    35,
    25],⟨areaIndex (6,7,8),true,(26179/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[64,
    37,
    51,
    63,
    6,
    39,
    28],⟨areaIndex (4,6,7),true,(119827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[51,
    24,
    49,
    52,
    68,
    5,
    45],⟨areaIndex (1,2,6),true,(114949/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[61,
    50,
    3],⟨areaIndex (0,3,7),true,(154393/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,7),true,(154393/500000)⟩,
    ⟨areaIndex (1,2,6),true,(114949/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(119827/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(26179/200000)⟩,
    ⟨areaIndex (3,6,7),true,(61393/500000)⟩,
    ⟨areaIndex (0,3,4),true,(124647/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(1359/10000)⟩,
    ⟨areaIndex (1,2,5),true,(149417/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 5,[58,
    51,
    2],⟨areaIndex (0,4,7),true,(305827/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[52,
    51,
    4],⟨areaIndex (0,7,8),true,(63379/200000)⟩⟩,
    .regular ⟨.polynomial 7,[48,
    3,
    42],⟨areaIndex (1,2,5),true,(300949/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    36,
    3,
    40,
    62],⟨areaIndex (3,4,7),true,(69477/500000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    41,
    59,
    0,
    32],⟨areaIndex (0,3,4),true,(126101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[73,
    48,
    63,
    71,
    5,
    50,
    1],⟨areaIndex (3,6,7),true,(123657/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[74,
    49,
    64,
    72,
    4,
    45,
    35],⟨areaIndex (6,7,8),true,(65607/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[74,
    47,
    61,
    73,
    6,
    49,
    38],⟨areaIndex (4,6,7),true,(15027/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,7),true,(15027/125000)⟩,
    ⟨areaIndex (6,7,8),true,(65607/500000)⟩,
    ⟨areaIndex (3,6,7),true,(123657/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(126101/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(69477/500000)⟩,
    ⟨areaIndex (1,2,5),true,(300949/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(63379/200000)⟩,
    ⟨areaIndex (0,4,7),true,(305827/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[61,
    34,
    59,
    62,
    78,
    5,
    55],⟨areaIndex (1,2,6),true,(57587/500000)⟩⟩,
    .regular ⟨.polynomial 4,[71,
    60,
    3],⟨areaIndex (0,3,7),true,(309657/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[68,
    61,
    2],⟨areaIndex (0,4,7),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 6,[62,
    61,
    4],⟨areaIndex (0,7,8),true,(158607/500000)⟩⟩,
    .regular ⟨.polynomial 7,[58,
    3,
    52],⟨areaIndex (1,2,5),true,(150587/500000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    46,
    3,
    50,
    72],⟨areaIndex (3,4,7),true,(34873/250000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    51,
    69,
    0,
    42],⟨areaIndex (0,3,4),true,(25261/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[83,
    58,
    73,
    81,
    5,
    60,
    1],⟨areaIndex (3,6,7),true,(61911/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,7),true,(61911/500000)⟩,
    ⟨areaIndex (0,3,4),true,(25261/200000)⟩,
    ⟨areaIndex (3,4,7),true,(34873/250000)⟩,
    ⟨areaIndex (1,2,5),true,(150587/500000)⟩,
    ⟨areaIndex (0,7,8),true,(158607/500000)⟩,
    ⟨areaIndex (0,4,7),true,(38277/125000)⟩,
    ⟨areaIndex (0,3,7),true,(309657/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(57587/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[84,
    59,
    74,
    82,
    4,
    55,
    45],⟨areaIndex (6,7,8),true,(131251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[84,
    57,
    71,
    83,
    6,
    59,
    48],⟨areaIndex (4,6,7),true,(60133/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[71,
    44,
    69,
    72,
    88,
    5,
    65],⟨areaIndex (1,2,6),true,(57599/500000)⟩⟩,
    .regular ⟨.polynomial 4,[81,
    70,
    3],⟨areaIndex (0,3,7),true,(154911/500000)⟩⟩,
    .regular ⟨.polynomial 5,[78,
    71,
    2],⟨areaIndex (0,4,7),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 6,[72,
    71,
    4],⟨areaIndex (0,7,8),true,(317251/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[68,
    3,
    62],⟨areaIndex (1,2,5),true,(150599/500000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    56,
    3,
    60,
    82],⟨areaIndex (3,4,7),true,(2181/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,7),true,(2181/15625)⟩,
    ⟨areaIndex (1,2,5),true,(150599/500000)⟩,
    ⟨areaIndex (0,7,8),true,(317251/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(153133/500000)⟩,
    ⟨areaIndex (0,3,7),true,(154911/500000)⟩,
    ⟨areaIndex (1,2,6),true,(57599/500000)⟩,
    ⟨areaIndex (4,6,7),true,(60133/500000)⟩,
    ⟨areaIndex (6,7,8),true,(131251/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 3,[3,
    61,
    79,
    0,
    52],⟨areaIndex (0,3,4),true,(63167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[93,
    68,
    83,
    91,
    5,
    70,
    1],⟨areaIndex (3,6,7),true,(30963/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[94,
    69,
    84,
    92,
    4,
    65,
    55],⟨areaIndex (6,7,8),true,(26251/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[94,
    67,
    81,
    93,
    6,
    69,
    58],⟨areaIndex (4,6,7),true,(7517/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[81,
    54,
    79,
    82,
    98,
    5,
    75],⟨areaIndex (1,2,6),true,(115201/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[91,
    80,
    3],⟨areaIndex (0,3,7),true,(77463/250000)⟩⟩,
    .regular ⟨.polynomial 5,[88,
    81,
    2],⟨areaIndex (0,4,7),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 6,[82,
    81,
    4],⟨areaIndex (0,7,8),true,(63451/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,8),true,(63451/200000)⟩,
    ⟨areaIndex (0,4,7),true,(9571/31250)⟩,
    ⟨areaIndex (0,3,7),true,(77463/250000)⟩,
    ⟨areaIndex (1,2,6),true,(115201/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(7517/62500)⟩,
    ⟨areaIndex (6,7,8),true,(26251/200000)⟩,
    ⟨areaIndex (3,6,7),true,(30963/250000)⟩,
    ⟨areaIndex (0,3,4),true,(63167/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 7,[78,
    3,
    72],⟨areaIndex (1,2,5),true,(301201/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    66,
    3,
    70,
    71],⟨areaIndex (0,3,8),true,(170979/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    67,
    4,
    71,
    93],⟨areaIndex (3,4,7),true,(349/2500)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    72,
    90,
    0,
    63],⟨areaIndex (0,3,4),true,(63169/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[104,
    79,
    94,
    102,
    6,
    81,
    1],⟨areaIndex (3,6,7),true,(61929/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,8,false⟩,[105,
    80,
    95,
    103,
    3,
    81,
    74],⟨areaIndex (3,6,8),true,(1549/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[106,
    81,
    96,
    104,
    6,
    77,
    67],⟨areaIndex (6,7,8),true,(16407/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[106,
    79,
    93,
    105,
    8,
    81,
    70],⟨areaIndex (4,6,7),true,(120273/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(16407/125000)⟩,
    ⟨areaIndex (3,6,8),true,(1549/12500)⟩,
    ⟨areaIndex (3,6,7),true,(61929/500000)⟩,
    ⟨areaIndex (0,3,4),true,(63169/500000)⟩,
    ⟨areaIndex (3,4,7),true,(349/2500)⟩,
    ⟨areaIndex (0,3,8),true,(170979/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 4,[102,
    91,
    3],⟨areaIndex (0,3,7),true,(154929/500000)⟩⟩,
    .regular ⟨.polynomial 5,[99,
    92,
    1],⟨areaIndex (0,4,7),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[93,
    92,
    3],⟨areaIndex (0,7,8),true,(39657/125000)⟩⟩,
    .regular ⟨.polynomial 8,[112,
    80,
    7,
    87,
    102],⟨areaIndex (2,3,4),true,(31841/250000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    77,
    3,
    81,
    103],⟨areaIndex (3,4,7),true,(139603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[113,
    88,
    103,
    111,
    4,
    90,
    0],⟨areaIndex (3,6,7),true,(123859/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[108,
    97,
    0],⟨areaIndex (0,3,7),true,(309859/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,7),true,(309859/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(123859/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(139603/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(31841/250000)⟩,
    ⟨areaIndex (0,7,8),true,(39657/125000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(154929/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def bounds : List Endpoint := state8

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage116Coordinates.final_holds S ht hg
  have hs := Context43.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed46 S ht hg hbox hs,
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
  exact h9

theorem bound134 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (2,4,8),true,(158941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound170 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,5,8),true,(13097/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound185 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound200 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,6,7),false,(186909/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound250 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,4,6),false,(657223/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound251 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,5,6),false,(137537/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound256 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (5,6,7),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound258 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound261 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound369 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (0,3,4),true,(63169/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound385 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,6,8),true,(1549/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound386 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (6,7,8),true,(16407/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound388 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound396 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (0,7,8),true,(39657/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound398 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (2,3,4),true,(31841/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound400 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,4,7),true,(139603/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound401 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (3,6,7),true,(123859/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound405 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context43.given) :
    (⟨areaIndex (0,3,7),true,(309859/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage116Areas
