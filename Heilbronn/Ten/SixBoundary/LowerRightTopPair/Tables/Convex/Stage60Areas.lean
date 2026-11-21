module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage43Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage60Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 60 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage60Areas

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
local notation "facts" => Context20.facts

theorem previous43 (hg : AllHold (SFact.Holds W) Context20.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context20.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound30 S ht (previous43 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(208470807119/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (208470807119/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound46 S ht (previous43 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(209952535753/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (209952535753/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound72 S ht (previous43 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound104 S ht (previous43 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound162 S ht (previous43 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(379508744073/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (379508744073/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(12171/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound182 S ht (previous43 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(350283480993/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (350283480993/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound198 S ht (previous43 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(93403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound200 S ht (previous43 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(19439/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound224 S ht (previous43 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(19439/200000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93403/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(350283480993/1000000000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(12171/125000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(379508744073/1000000000000)⟩,
    ⟨areaIndex (3,4,6),true,(61123/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,7),true,(37679/125000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(37679/125000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),false,(209952535753/250000000000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(208470807119/250000000000)⟩,
    ⟨areaIndex (0,3,4),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,8) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .affine (0,4,6,8)
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (1,2,5,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,5,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,5,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨8,0,3,4,9⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,0,5,8,9⟩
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[28,
    4,
    24],⟨areaIndex (0,4,8),true,(279403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[36,
    15,
    27,
    35,
    0,
    17,
    9],⟨areaIndex (4,6,8),true,(118327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[27,
    3,
    26,
    28,
    40,
    25,
    24],⟨areaIndex (1,2,6),true,(116081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[28,
    4,
    27,
    29,
    40,
    24,
    23],⟨areaIndex (1,3,6),true,(113597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[29,
    5,
    28,
    30,
    40,
    22,
    21],⟨areaIndex (1,6,7),true,(116081/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[33,
    29,
    3],⟨areaIndex (0,4,8),true,(304327/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[25,
    3,
    20],⟨areaIndex (1,2,5),true,(302081/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[26,
    3,
    18],⟨areaIndex (1,3,5),true,(299597/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,5),true,(299597/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(302081/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(304327/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(116081/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(113597/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(116081/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(118327/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(279403/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 4,[27,
    3,
    10],⟨areaIndex (1,5,7),true,(302081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[44,
    23,
    35,
    43,
    3,
    25,
    17],⟨areaIndex (4,6,8),true,(60857/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[35,
    11,
    34,
    36,
    48,
    3,
    32],⟨areaIndex (1,2,6),true,(116153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[36,
    12,
    35,
    37,
    48,
    3,
    31],⟨areaIndex (1,3,6),true,(57939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[37,
    13,
    36,
    38,
    48,
    3,
    29],⟨areaIndex (1,6,7),true,(116153/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[41,
    37,
    3],⟨areaIndex (0,4,8),true,(153857/500000)⟩⟩,
    .regular ⟨.polynomial 2,[33,
    3,
    28],⟨areaIndex (1,2,5),true,(302153/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[34,
    3,
    26],⟨areaIndex (1,3,5),true,(150939/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,3,5),true,(150939/500000)⟩,
    ⟨areaIndex (1,2,5),true,(302153/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(153857/500000)⟩,
    ⟨areaIndex (1,6,7),true,(116153/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(57939/500000)⟩,
    ⟨areaIndex (1,2,6),true,(116153/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(60857/500000)⟩,
    ⟨areaIndex (1,5,7),true,(302081/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 4,[35,
    3,
    18],⟨areaIndex (1,5,7),true,(302153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[52,
    31,
    43,
    51,
    3,
    33,
    25],⟨areaIndex (4,6,8),true,(61087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[43,
    19,
    42,
    44,
    56,
    3,
    40],⟨areaIndex (1,2,6),true,(116161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[44,
    20,
    43,
    45,
    56,
    3,
    39],⟨areaIndex (1,3,6),true,(116131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[45,
    21,
    44,
    46,
    56,
    3,
    37],⟨areaIndex (1,6,7),true,(116161/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[49,
    45,
    3],⟨areaIndex (0,4,8),true,(154087/500000)⟩⟩,
    .regular ⟨.polynomial 2,[41,
    3,
    36],⟨areaIndex (1,2,5),true,(302161/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[42,
    3,
    34],⟨areaIndex (1,3,5),true,(302131/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,5),true,(302131/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(302161/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(154087/500000)⟩,
    ⟨areaIndex (1,6,7),true,(116161/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(116131/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(116161/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(61087/500000)⟩,
    ⟨areaIndex (1,5,7),true,(302153/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 4,[43,
    3,
    26],⟨areaIndex (1,5,7),true,(302161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[60,
    39,
    51,
    59,
    3,
    41,
    33],⟨areaIndex (4,6,8),true,(122237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[51,
    27,
    50,
    52,
    64,
    3,
    48],⟨areaIndex (1,2,6),true,(58081/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[52,
    28,
    51,
    53,
    64,
    3,
    47],⟨areaIndex (1,3,6),true,(116159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[53,
    29,
    52,
    54,
    64,
    3,
    45],⟨areaIndex (1,6,7),true,(58081/500000)⟩⟩,
    .regular ⟨.polynomial 1,[57,
    53,
    3],⟨areaIndex (0,4,8),true,(308237/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[49,
    3,
    44],⟨areaIndex (1,2,5),true,(151081/500000)⟩⟩,
    .regular ⟨.polynomial 3,[50,
    3,
    42],⟨areaIndex (1,3,5),true,(302159/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,5),true,(302159/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(151081/500000)⟩,
    ⟨areaIndex (0,4,8),true,(308237/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(58081/500000)⟩,
    ⟨areaIndex (1,3,6),true,(116159/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(58081/500000)⟩,
    ⟨areaIndex (4,6,8),true,(122237/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(302161/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 4,[51,
    3,
    34],⟨areaIndex (1,5,7),true,(151081/500000)⟩⟩,
    .regular ⟨.polynomial 5,[63,
    36,
    3,
    42,
    45],⟨areaIndex (0,8,9),true,(24581/250000)⟩⟩,
    .regular ⟨.polynomial 6,[63,
    37,
    4,
    40,
    41],⟨areaIndex (0,4,9),true,(3329/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[70,
    49,
    61,
    69,
    5,
    51,
    43],⟨areaIndex (4,6,8),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[71,
    50,
    62,
    70,
    1,
    51,
    42],⟨areaIndex (4,6,9),true,(47419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[69,
    50,
    65,
    68,
    3,
    46,
    40],⟨areaIndex (6,8,9),true,(4689/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[63,
    39,
    62,
    64,
    75,
    6,
    58],⟨areaIndex (1,3,6),true,(58081/500000)⟩⟩,
    .regular ⟨.polynomial 1,[67,
    63,
    3],⟨areaIndex (0,4,8),true,(61649/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,8),true,(61649/200000)⟩,
    ⟨areaIndex (1,3,6),true,(58081/500000)⟩,
    ⟨areaIndex (6,8,9),true,(4689/50000)⟩,
    ⟨areaIndex (4,6,9),true,(47419/500000)⟩,
    ⟨areaIndex (4,6,8),true,(24449/200000)⟩,
    ⟨areaIndex (0,4,9),true,(3329/31250)⟩,
    ⟨areaIndex (0,8,9),true,(24581/250000)⟩,
    ⟨areaIndex (1,5,7),true,(151081/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 3,[59,
    1,
    51],⟨areaIndex (1,3,5),true,(151081/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[76,
    55,
    67,
    75,
    1,
    57,
    49],⟨areaIndex (4,6,8),true,(61123/500000)⟩⟩,
    .regular ⟨.polynomial 1,[70,
    66,
    0],⟨areaIndex (0,4,8),true,(154123/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,8),true,(154123/500000)⟩,
    ⟨areaIndex (4,6,8),true,(61123/500000)⟩,
    ⟨areaIndex (1,3,5),true,(151081/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def bounds : List Endpoint := state5

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage60Coordinates.final_holds S ht hg
  have hs := Context20.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed38 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  exact h6

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (0,3,4),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound166 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound186 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (3,6,9),true,(12171/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound202 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound228 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (6,7,9),true,(19439/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound303 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (1,2,5),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound305 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (1,5,7),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound310 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (4,6,9),true,(47419/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound311 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (6,8,9),true,(4689/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound314 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (1,3,5),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound318 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound319 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context20.given) :
    (⟨areaIndex (0,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage60Areas
