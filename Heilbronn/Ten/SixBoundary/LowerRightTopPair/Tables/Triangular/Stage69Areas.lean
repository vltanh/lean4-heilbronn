module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage64Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage69Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 69 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage69Areas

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
local notation "facts" => Context24.facts

theorem previous64 (hg : AllHold (SFact.Holds W) Context24.given) :
    AllHold (SFact.Holds W) Context22.given := by
  have hn : Context22.given.all (Context24.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(148361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound38 S ht (previous64 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound46 S ht (previous64 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound48 S ht (previous64 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound50 S ht (previous64 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(366571/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound59 S ht (previous64 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound76 S ht (previous64 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(306021/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound88 S ht (previous64 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound108 S ht (previous64 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,9)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound152 S ht (previous64 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound166 S ht (previous64 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(70361/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound184 S ht (previous64 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound202 S ht (previous64 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound204 S ht (previous64 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound206 S ht (previous64 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound213 S ht (previous64 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound222 S ht (previous64 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound225 S ht (previous64 hg)

def seeds : List Endpoint := [⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,6,9),true,(120273/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(137403/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩,
    ⟨areaIndex (3,6,8),true,(70361/250000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(120273/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(279/1000)⟩,
    ⟨areaIndex (1,5,8),true,(279/1000)⟩,
    ⟨areaIndex (1,5,7),true,(31107/100000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(279/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,3,5),true,(306021/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(31107/100000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(366571/500000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(323403/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(148361/500000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨1,2,3,5,8⟩
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def terms2 : SignedPoly := [((-1),[(1,3,8),
    (3,7,8)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(1,7,8)])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation3 : Relation := .affine (1,3,5,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,3,8,9)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,5,6,7)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,5,6,9)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,2,5,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7]

def steps0 : List Step := [.regular ⟨.polynomial 0,[29,
    21,
    28,
    24,
    26],⟨areaIndex (1,2,8),true,(116619/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[21,
    11,
    20,
    14,
    1],⟨areaIndex (1,3,9),true,(96419/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [26,
    13] ⟨areaIndex (1,7,8),true,(48839/250000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[36,
    7,
    34,
    37,
    44,
    30,
    27],⟨areaIndex (1,3,6),true,(2711/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[37,
    8,
    35,
    38,
    44,
    26,
    1],⟨areaIndex (1,6,7),true,(127169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[38,
    9,
    36,
    39,
    44,
    25,
    24],⟨areaIndex (1,6,9),true,(56417/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[20,
    7,
    16,
    19,
    35,
    34,
    5],⟨areaIndex (1,2,9),true,(65757/500000)⟩⟩,
    .regular ⟨.polynomial 3,[30,
    3,
    22],⟨areaIndex (1,3,5),true,(6431/20000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,5),true,(6431/20000)⟩,
    ⟨areaIndex (1,2,9),true,(65757/500000)⟩,
    ⟨areaIndex (1,6,9),true,(56417/500000)⟩,
    ⟨areaIndex (1,6,7),true,(127169/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(2711/20000)⟩,
    ⟨areaIndex (1,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (1,3,9),true,(96419/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(116619/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 4,[27,
    6,
    18],⟨areaIndex (1,3,8),true,(282419/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[32,
    4,
    14],⟨areaIndex (1,5,7),true,(313169/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[33,
    4,
    13],⟨areaIndex (1,5,9),true,(149417/500000)⟩⟩,
    .regular ⟨.polynomial 0,[40,
    32,
    39,
    2,
    37],⟨areaIndex (1,2,8),true,(117719/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[1,
    22,
    31,
    25,
    12],⟨areaIndex (1,3,9),true,(2539/25000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    24] ⟨areaIndex (1,7,8),true,(791/4000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[47,
    18,
    45,
    48,
    55,
    6,
    5],⟨areaIndex (1,3,6),true,(13757/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[48,
    19,
    46,
    49,
    55,
    5,
    1],⟨areaIndex (1,6,7),true,(3989/31250)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,7),true,(3989/31250)⟩,
    ⟨areaIndex (1,3,6),true,(13757/100000)⟩,
    ⟨areaIndex (1,7,8),true,(791/4000)⟩,
    ⟨areaIndex (1,3,9),true,(2539/25000)⟩,
    ⟨areaIndex (1,2,8),true,(117719/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(149417/500000)⟩,
    ⟨areaIndex (1,5,7),true,(313169/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(282419/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[49,
    20,
    47,
    50,
    55,
    5,
    35],⟨areaIndex (1,6,9),true,(114949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[49,
    20,
    47,
    51,
    59,
    45,
    10],⟨areaIndex (1,2,6),true,(31387/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[32,
    19,
    28,
    31,
    47,
    46,
    6],⟨areaIndex (1,2,9),true,(13169/100000)⟩⟩,
    .regular ⟨.polynomial 7,[42,
    1,
    37],⟨areaIndex (1,2,5),true,(77887/250000)⟩⟩,
    .regular ⟨.polynomial 3,[43,
    5,
    35],⟨areaIndex (1,3,5),true,(32357/100000)⟩⟩,
    .regular ⟨.polynomial 4,[40,
    8,
    31],⟨areaIndex (1,3,8),true,(7189/25000)⟩⟩,
    .regular ⟨.polynomial 5,[45,
    6,
    27],⟨areaIndex (1,5,7),true,(19603/62500)⟩⟩,
    .regular ⟨.polynomial 6,[46,
    6,
    26],⟨areaIndex (1,5,9),true,(300949/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,5,9),true,(300949/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(19603/62500)⟩,
    ⟨areaIndex (1,3,8),true,(7189/25000)⟩,
    ⟨areaIndex (1,3,5),true,(32357/100000)⟩,
    ⟨areaIndex (1,2,5),true,(77887/250000)⟩,
    ⟨areaIndex (1,2,9),true,(13169/100000)⟩,
    ⟨areaIndex (1,2,6),true,(31387/250000)⟩,
    ⟨areaIndex (1,6,9),true,(114949/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 0,[53,
    45,
    4,
    2,
    50],⟨areaIndex (1,2,8),true,(23903/200000)⟩⟩,
    .regular ⟨.polynomial 1,[1,
    35,
    44,
    38,
    25],⟨areaIndex (1,3,9),true,(25527/250000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    37] ⟨areaIndex (1,7,8),true,(4027/20000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[60,
    31,
    58,
    61,
    68,
    6,
    5],⟨areaIndex (1,3,6),true,(69167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[61,
    32,
    59,
    62,
    68,
    5,
    1],⟨areaIndex (1,6,7),true,(128083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[62,
    33,
    60,
    63,
    68,
    5,
    48],⟨areaIndex (1,6,9),true,(57587/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[62,
    33,
    60,
    64,
    72,
    10,
    11],⟨areaIndex (1,2,6),true,(12563/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[45,
    32,
    41,
    44,
    60,
    11,
    6],⟨areaIndex (1,2,9),true,(33013/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,9),true,(33013/250000)⟩,
    ⟨areaIndex (1,2,6),true,(12563/100000)⟩,
    ⟨areaIndex (1,6,9),true,(57587/500000)⟩,
    ⟨areaIndex (1,6,7),true,(128083/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(69167/500000)⟩,
    ⟨areaIndex (1,7,8),true,(4027/20000)⟩,
    ⟨areaIndex (1,3,9),true,(25527/250000)⟩,
    ⟨areaIndex (1,2,8),true,(23903/200000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 7,[55,
    1,
    50],⟨areaIndex (1,2,5),true,(31163/100000)⟩⟩,
    .regular ⟨.polynomial 3,[56,
    5,
    48],⟨areaIndex (1,3,5),true,(162167/500000)⟩⟩,
    .regular ⟨.polynomial 4,[53,
    8,
    44],⟨areaIndex (1,3,8),true,(72027/250000)⟩⟩,
    .regular ⟨.polynomial 5,[58,
    6,
    40],⟨areaIndex (1,5,7),true,(314083/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[59,
    6,
    39],⟨areaIndex (1,5,9),true,(150587/500000)⟩⟩,
    .regular ⟨.polynomial 0,[66,
    58,
    4,
    2,
    63],⟨areaIndex (1,2,8),true,(29929/250000)⟩⟩,
    .regular ⟨.polynomial 1,[1,
    48,
    57,
    51,
    38],⟨areaIndex (1,3,9),true,(51083/500000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    50] ⟨areaIndex (1,7,8),true,(100867/500000)⟩]
def state4 : List Endpoint := [⟨areaIndex (1,7,8),true,(100867/500000)⟩,
    ⟨areaIndex (1,3,9),true,(51083/500000)⟩,
    ⟨areaIndex (1,2,8),true,(29929/250000)⟩,
    ⟨areaIndex (1,5,9),true,(150587/500000)⟩,
    ⟨areaIndex (1,5,7),true,(314083/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(72027/250000)⟩,
    ⟨areaIndex (1,3,5),true,(162167/500000)⟩,
    ⟨areaIndex (1,2,5),true,(31163/100000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[73,
    44,
    71,
    74,
    81,
    6,
    5],⟨areaIndex (1,3,6),true,(69237/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[74,
    45,
    72,
    75,
    81,
    5,
    1],⟨areaIndex (1,6,7),true,(12817/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[75,
    46,
    73,
    76,
    81,
    5,
    61],⟨areaIndex (1,6,9),true,(57599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[75,
    46,
    73,
    77,
    85,
    10,
    11],⟨areaIndex (1,2,6),true,(125687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[58,
    45,
    54,
    57,
    73,
    11,
    6],⟨areaIndex (1,2,9),true,(132097/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[68,
    1,
    63],⟨areaIndex (1,2,5),true,(311687/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[69,
    5,
    61],⟨areaIndex (1,3,5),true,(162237/500000)⟩⟩,
    .regular ⟨.polynomial 4,[66,
    8,
    57],⟨areaIndex (1,3,8),true,(144083/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,3,8),true,(144083/500000)⟩,
    ⟨areaIndex (1,3,5),true,(162237/500000)⟩,
    ⟨areaIndex (1,2,5),true,(311687/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(132097/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(125687/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(57599/500000)⟩,
    ⟨areaIndex (1,6,7),true,(12817/100000)⟩,
    ⟨areaIndex (1,3,6),true,(69237/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 5,[71,
    6,
    53],⟨areaIndex (1,5,7),true,(31417/100000)⟩⟩,
    .regular ⟨.polynomial 6,[72,
    6,
    52],⟨areaIndex (1,5,9),true,(150599/500000)⟩⟩,
    .regular ⟨.polynomial 0,[79,
    71,
    4,
    2,
    76],⟨areaIndex (1,2,8),true,(14969/125000)⟩⟩,
    .regular ⟨.polynomial 1,[1,
    61,
    70,
    64,
    51],⟨areaIndex (1,3,9),true,(102173/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    63] ⟨areaIndex (1,7,8),true,(100887/500000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[86,
    57,
    84,
    87,
    94,
    6,
    5],⟨areaIndex (1,3,6),true,(27699/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[87,
    58,
    85,
    88,
    94,
    5,
    1],⟨areaIndex (1,6,7),true,(16023/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[88,
    59,
    86,
    89,
    94,
    5,
    74],⟨areaIndex (1,6,9),true,(115201/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,9),true,(115201/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(16023/125000)⟩,
    ⟨areaIndex (1,3,6),true,(27699/200000)⟩,
    ⟨areaIndex (1,7,8),true,(100887/500000)⟩,
    ⟨areaIndex (1,3,9),true,(102173/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(14969/125000)⟩,
    ⟨areaIndex (1,5,9),true,(150599/500000)⟩,
    ⟨areaIndex (1,5,7),true,(31417/100000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[88,
    59,
    86,
    90,
    98,
    10,
    11],⟨areaIndex (1,2,6),true,(1257/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[71,
    58,
    67,
    70,
    86,
    11,
    6],⟨areaIndex (1,2,9),true,(8257/62500)⟩⟩,
    .regular ⟨.polynomial 7,[81,
    1,
    76],⟨areaIndex (1,2,5),true,(3117/10000)⟩⟩,
    .regular ⟨.polynomial 3,[82,
    5,
    74],⟨areaIndex (1,3,5),true,(64899/200000)⟩⟩,
    .regular ⟨.polynomial 4,[79,
    8,
    70],⟨areaIndex (1,3,8),true,(288173/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[84,
    6,
    66],⟨areaIndex (1,5,7),true,(39273/125000)⟩⟩,
    .regular ⟨.polynomial 6,[85,
    6,
    65],⟨areaIndex (1,5,9),true,(301201/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[92,
    84,
    4,
    2,
    89],⟨areaIndex (1,2,8),true,(59879/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,2,8),true,(59879/500000)⟩,
    ⟨areaIndex (1,5,9),true,(301201/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(39273/125000)⟩,
    ⟨areaIndex (1,3,8),true,(288173/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(64899/200000)⟩,
    ⟨areaIndex (1,2,5),true,(3117/10000)⟩,
    ⟨areaIndex (1,2,9),true,(8257/62500)⟩,
    ⟨areaIndex (1,2,6),true,(1257/10000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.support 2 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [3,
    75] ⟨areaIndex (1,7,8),true,(201779/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[98,
    69,
    96,
    99,
    106,
    5,
    4],⟨areaIndex (1,3,6),true,(69249/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[99,
    70,
    97,
    100,
    106,
    4,
    1],⟨areaIndex (1,6,7),true,(64093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[99,
    70,
    97,
    101,
    109,
    8,
    9],⟨areaIndex (1,2,6),true,(125703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[82,
    69,
    78,
    81,
    97,
    9,
    4],⟨areaIndex (1,2,9),true,(26423/200000)⟩⟩,
    .regular ⟨.polynomial 7,[92,
    1,
    87],⟨areaIndex (1,2,5),true,(311703/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[93,
    4,
    85],⟨areaIndex (1,3,5),true,(162249/500000)⟩⟩,
    .regular ⟨.polynomial 5,[94,
    4,
    76],⟨areaIndex (1,5,7),true,(157093/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,5,7),true,(157093/500000)⟩,
    ⟨areaIndex (1,3,5),true,(162249/500000)⟩,
    ⟨areaIndex (1,2,5),true,(311703/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(26423/200000)⟩,
    ⟨areaIndex (1,2,6),true,(125703/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(64093/500000)⟩,
    ⟨areaIndex (1,3,6),true,(69249/500000)⟩,
    ⟨areaIndex (1,7,8),true,(201779/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[104,
    75,
    102,
    106,
    114,
    2,
    3],⟨areaIndex (1,2,6),true,(15713/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[87,
    74,
    83,
    86,
    98,
    1,
    8],⟨areaIndex (1,7,9),true,(72791/500000)⟩⟩,
    .regular ⟨.polynomial 7,[97,
    1,
    92],⟨areaIndex (1,2,5),true,(38963/125000)⟩⟩,
    .regular ⟨.polynomial 0,[104,
    96,
    0,
    14,
    101],⟨areaIndex (1,2,8),true,(1497/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[90,
    77,
    86,
    89,
    105,
    1,
    0],⟨areaIndex (1,2,9),true,(33029/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,2,9),true,(33029/250000)⟩,
    ⟨areaIndex (1,2,8),true,(1497/12500)⟩,
    ⟨areaIndex (1,2,5),true,(38963/125000)⟩,
    ⟨areaIndex (1,7,9),true,(72791/500000)⟩,
    ⟨areaIndex (1,2,6),true,(15713/125000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def bounds : List Endpoint := state9

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage69Coordinates.final_holds S ht hg
  have hs := Context24.facts_hold S ht hg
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
    simp only [clauses,List.forall_mem_cons]
    exact ⟨clause0_holds S hs,
      clause1_holds S hs,
      clause2_holds S hs,
      clause3_holds S hs,
      clause4_holds S hs,
      clause5_holds S hs,
      clause6_holds S hs,
      clause7_holds S hs,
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
  exact h10

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (0,3,8),true,(148361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (0,4,9),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound168 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound186 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (3,6,8),true,(70361/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound204 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (4,6,9),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound215 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound224 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound346 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,6,9),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound356 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,3,8),true,(288173/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,5,9),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound363 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,7,8),true,(201779/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound366 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,3,6),true,(69249/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound367 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,6,7),true,(64093/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound374 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,3,5),true,(162249/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound375 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,5,7),true,(157093/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound380 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,2,6),true,(15713/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,7,9),true,(72791/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound382 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,2,5),true,(38963/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound384 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context24.given) :
    (⟨areaIndex (1,2,9),true,(33029/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage69Areas
