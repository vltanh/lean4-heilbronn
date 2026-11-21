module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage133Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage134Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 134 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage134Areas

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
local notation "facts" => Context50.facts

theorem previous133 (hg : AllHold (SFact.Holds W) Context50.given) :
    AllHold (SFact.Holds W) Context49.given := by
  have hn : Context49.given.all (Context50.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(324483703/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (324483703/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound10 S ht (previous133 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(30997/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound18 S ht (previous133 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(19377/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound20 S ht (previous133 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(155049/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound36 S ht (previous133 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(12397/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound44 S ht (previous133 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(42723/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound46 S ht (previous133 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(19377/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound54 S ht (previous133 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(153574685861/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (153574685861/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(24631/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound64 S ht (previous133 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(38401/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,9) true false [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12])] (38401/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(949/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound76 S ht (previous133 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(170531/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound92 S ht (previous133 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(154603/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound94 S ht (previous133 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(450053/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (450053/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(325417/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound120 S ht (previous133 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (32049300591/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(4419/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound168 S ht (previous133 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(62049/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound182 S ht (previous133 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound193 S ht (previous133 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(62407/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound202 S ht (previous133 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,6,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(2175117999/3125000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (2175117999/3125000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound213 S ht (previous133 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound217 S ht (previous133 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage133Areas.bound225 S ht (previous133 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given)
    (hbox : Box.Holds Stage134Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),false,(2175117999/3125000000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,7),true,(62407/500000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(62049/500000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(4419/31250)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(325417/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),false,(450053/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(154603/500000)⟩,
    ⟨areaIndex (1,3,8),true,(170531/500000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,4),false,(223341/250000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(949/8000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(38401/50000)⟩,
    ⟨areaIndex (0,6,9),true,(24631/250000)⟩,
    ⟨areaIndex (0,6,8),false,(153574685861/250000000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(19377/62500)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(42723/125000)⟩,
    ⟨areaIndex (0,4,6),true,(12397/100000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,7),true,(155049/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(19377/62500)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(30997/100000)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(324483703/500000000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (4,6,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def terms2 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation3 : Relation := .affine (1,6,7,8)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (4,6,8,9)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,2,5,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,5,6,7)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,2,6,9)
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,3,6,9)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,3,6,7)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,3,6,8)
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def terms14 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .affine (1,2,5,6)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,2,6,8)
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨2,1,4,5,8⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,4,8,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨1,0,3,4,8⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨1,2,4,5,8⟩
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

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
    clause20]

def steps0 : List Step := [.regular ⟨.polynomial 0,[10,
    1,
    6],⟨areaIndex (4,6,9),false,(255019/500000)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    7,
    33,
    18,
    14],⟨areaIndex (1,4,9),true,(22307/200000)⟩⟩,
    .support 2 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [13,
    56] ⟨areaIndex (0,4,8),true,(111463/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[76,
    48,
    67,
    73,
    61,
    1,
    20],⟨areaIndex (4,6,9),true,(11957/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[55,
    29,
    45,
    54,
    37,
    25,
    13],⟨areaIndex (6,7,8),true,(153061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,1,2,true⟩,[43,
    11,
    37,
    3,
    56,
    53],⟨areaIndex (1,2,9),false,(651533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,7,8,true⟩,[24,
    12,
    20,
    23,
    21,
    14],⟨areaIndex (7,8,9),false,(15143/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[17,
    8,
    13,
    3,
    27,
    23,
    22],⟨areaIndex (3,7,9),true,(103623/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,7,9),true,(103623/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(15143/31250)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(153061/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(11957/125000)⟩,
    ⟨areaIndex (0,4,8),true,(111463/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(22307/200000)⟩,
    ⟨areaIndex (4,6,9),false,(255019/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[16,
    8,
    14,
    15,
    69,
    65,
    64],⟨areaIndex (0,5,9),true,(59453/500000)⟩⟩,
    .regular ⟨.polynomial 3,[45,
    44,
    4],⟨areaIndex (1,7,8),true,(339061/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[16,
    6,
    11],⟨areaIndex (4,6,8),true,(35207/125000)⟩⟩,
    .regular ⟨.polynomial 5,[70,
    30,
    8,
    31,
    19],⟨areaIndex (0,3,4),true,(142621/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[62,
    1,
    47,
    37,
    52],⟨areaIndex (2,6,8),true,(5841/62500)⟩⟩,
    .support 2 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [2,
    67] ⟨areaIndex (0,4,8),true,(4501/40000)⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[65,
    39,
    55,
    64,
    4,
    35,
    23],⟨areaIndex (6,7,8),true,(77403/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[9,
    37,
    49,
    65,
    86,
    81,
    6],⟨areaIndex (0,5,6),true,(25739/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6),true,(25739/200000)⟩,
    ⟨areaIndex (6,7,8),true,(77403/500000)⟩,
    ⟨areaIndex (0,4,8),true,(4501/40000)⟩,
    ⟨areaIndex (2,6,8),true,(5841/62500)⟩,
    ⟨areaIndex (0,3,4),true,(142621/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(35207/125000)⟩,
    ⟨areaIndex (1,7,8),true,(339061/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(59453/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[55,
    28,
    52,
    57,
    59,
    33,
    8],⟨areaIndex (3,6,9),true,(15539/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[35,
    23,
    31,
    34,
    47,
    42,
    4],⟨areaIndex (2,6,9),true,(93081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[36,
    24,
    32,
    35,
    34,
    30,
    3],⟨areaIndex (6,7,9),true,(129703/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    84,
    42],⟨areaIndex (0,2,5),true,(62939/200000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    75,
    24],⟨areaIndex (0,5,7),true,(62939/200000)⟩⟩,
    .regular ⟨.polynomial 9,[71,
    55,
    3],⟨areaIndex (1,2,9),true,(152353/500000)⟩⟩,
    .regular ⟨.polynomial 10,[67,
    56,
    5],⟨areaIndex (1,3,9),true,(38789/125000)⟩⟩,
    .regular ⟨.polynomial 3,[59,
    58,
    8],⟨areaIndex (1,7,8),true,(170403/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,7,8),true,(170403/500000)⟩,
    ⟨areaIndex (1,3,9),true,(38789/125000)⟩,
    ⟨areaIndex (1,2,9),true,(152353/500000)⟩,
    ⟨areaIndex (0,5,7),true,(62939/200000)⟩,
    ⟨areaIndex (0,2,5),true,(62939/200000)⟩,
    ⟨areaIndex (6,7,9),true,(129703/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(93081/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(15539/125000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 11,[12,
    39,
    87,
    43,
    86],⟨areaIndex (3,4,7),true,(141851/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[84,
    44,
    11,
    0,
    33],⟨areaIndex (0,3,4),true,(71439/500000)⟩⟩,
    .regular ⟨.polynomial 1,[3,
    32,
    58,
    43,
    39],⟨areaIndex (1,4,9),true,(55921/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[100,
    72,
    91,
    97,
    85,
    0,
    44],⟨areaIndex (4,6,9),true,(957/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[95,
    53,
    88,
    93,
    91,
    57,
    3],⟨areaIndex (3,6,7),true,(2483/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[81,
    10,
    82,
    84,
    104,
    78,
    7],⟨areaIndex (1,2,6),true,(23727/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[81,
    55,
    71,
    0,
    74,
    57,
    49],⟨areaIndex (3,6,8),true,(19383/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[82,
    56,
    72,
    1,
    7,
    52,
    40],⟨areaIndex (6,7,8),true,(155031/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (6,7,8),true,(155031/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(19383/125000)⟩,
    ⟨areaIndex (1,2,6),true,(23727/200000)⟩,
    ⟨areaIndex (3,6,7),true,(2483/20000)⟩,
    ⟨areaIndex (4,6,9),true,(957/10000)⟩,
    ⟨areaIndex (1,4,9),true,(55921/500000)⟩,
    ⟨areaIndex (0,3,4),true,(71439/500000)⟩,
    ⟨areaIndex (3,4,7),true,(141851/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[26,
    14,
    66,
    2,
    103,
    12,
    23],⟨areaIndex (0,5,6),true,(129361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[72,
    45,
    69,
    74,
    10,
    50,
    25],⟨areaIndex (3,6,9),true,(124467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[52,
    40,
    48,
    51,
    5,
    46,
    2],⟨areaIndex (6,7,9),true,(8111/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[45,
    36,
    41,
    7,
    10,
    6,
    50],⟨areaIndex (3,7,9),true,(103689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[44,
    36,
    42,
    43,
    97,
    15,
    92],⟨areaIndex (0,5,9),true,(59731/500000)⟩⟩,
    .regular ⟨.polynomial 7,[4,
    102,
    60],⟨areaIndex (0,2,5),true,(315361/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[102,
    93,
    9],⟨areaIndex (0,3,7),true,(6203/20000)⟩⟩,
    .regular ⟨.polynomial 8,[6,
    94,
    43],⟨areaIndex (0,5,7),true,(315361/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,7),true,(315361/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(6203/20000)⟩,
    ⟨areaIndex (0,2,5),true,(315361/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(59731/500000)⟩,
    ⟨areaIndex (3,7,9),true,(103689/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(8111/62500)⟩,
    ⟨areaIndex (3,6,9),true,(124467/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(129361/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 9,[10,
    74,
    22],⟨areaIndex (1,2,9),true,(76179/250000)⟩⟩,
    .regular ⟨.polynomial 13,[86,
    76,
    10],⟨areaIndex (1,3,8),true,(42633/125000)⟩⟩,
    .regular ⟨.polynomial 10,[87,
    76,
    8],⟨areaIndex (1,3,9),true,(310467/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[79,
    78,
    11],⟨areaIndex (1,7,8),true,(341031/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[50,
    16,
    45],⟨areaIndex (4,6,8),true,(2817/10000)⟩⟩,
    .regular ⟨.polynomial 11,[19,
    60,
    6,
    64,
    107],⟨areaIndex (3,4,7),true,(70953/500000)⟩⟩,
    .regular ⟨.polynomial 5,[105,
    65,
    32,
    0,
    54],⟨areaIndex (0,3,4),true,(71443/500000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    2,
    82,
    72,
    87],⟨areaIndex (2,6,8),true,(46737/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,8),true,(46737/500000)⟩,
    ⟨areaIndex (0,3,4),true,(71443/500000)⟩,
    ⟨areaIndex (3,4,7),true,(70953/500000)⟩,
    ⟨areaIndex (4,6,8),true,(2817/10000)⟩,
    ⟨areaIndex (1,7,8),true,(341031/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(310467/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(42633/125000)⟩,
    ⟨areaIndex (1,2,9),true,(76179/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 1,[5,
    54,
    80,
    65,
    61],⟨areaIndex (1,4,9),true,(22377/200000)⟩⟩,
    .support 2 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [4,
    103] ⟨areaIndex (0,4,8),true,(56271/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [21,
    78] ⟨areaIndex (2,3,6),true,(46517/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[124,
    96,
    115,
    121,
    109,
    2,
    68],⟨areaIndex (4,6,9),true,(47853/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[119,
    77,
    112,
    117,
    13,
    81,
    6],⟨areaIndex (3,6,7),true,(124163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[105,
    18,
    106,
    108,
    128,
    102,
    12],⟨areaIndex (1,2,6),true,(29659/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[105,
    79,
    95,
    0,
    12,
    81,
    73],⟨areaIndex (3,6,8),true,(31013/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[106,
    80,
    96,
    1,
    11,
    76,
    64],⟨areaIndex (6,7,8),true,(7753/50000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (6,7,8),true,(7753/50000)⟩,
    ⟨areaIndex (3,6,8),true,(31013/200000)⟩,
    ⟨areaIndex (1,2,6),true,(29659/250000)⟩,
    ⟨areaIndex (3,6,7),true,(124163/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(47853/500000)⟩,
    ⟨areaIndex (2,3,6),true,(46517/500000)⟩,
    ⟨areaIndex (0,4,8),true,(56271/500000)⟩,
    ⟨areaIndex (1,4,9),true,(22377/200000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[50,
    38,
    90,
    2,
    127,
    18,
    19],⟨areaIndex (0,5,6),true,(64779/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[96,
    69,
    93,
    98,
    14,
    74,
    21],⟨areaIndex (3,6,9),true,(24899/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[76,
    64,
    72,
    75,
    7,
    83,
    10],⟨areaIndex (2,6,9),true,(9309/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[77,
    65,
    73,
    76,
    6,
    71,
    3],⟨areaIndex (6,7,9),true,(12979/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[70,
    61,
    66,
    8,
    14,
    7,
    75],⟨areaIndex (3,7,9),true,(51849/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[69,
    61,
    67,
    68,
    122,
    21,
    117],⟨areaIndex (0,5,9),true,(59771/500000)⟩⟩,
    .regular ⟨.polynomial 7,[5,
    127,
    85],⟨areaIndex (0,2,5),true,(157779/500000)⟩⟩,
    .regular ⟨.polynomial 12,[127,
    118,
    10],⟨areaIndex (0,3,7),true,(310163/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,7),true,(310163/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(157779/500000)⟩,
    ⟨areaIndex (0,5,9),true,(59771/500000)⟩,
    ⟨areaIndex (3,7,9),true,(51849/500000)⟩,
    ⟨areaIndex (6,7,9),true,(12979/100000)⟩,
    ⟨areaIndex (2,6,9),true,(9309/100000)⟩,
    ⟨areaIndex (3,6,9),true,(24899/200000)⟩,
    ⟨areaIndex (0,5,6),true,(64779/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 8,[7,
    119,
    68],⟨areaIndex (0,5,7),true,(157779/500000)⟩⟩,
    .regular ⟨.polynomial 15,[102,
    11,
    88],⟨areaIndex (1,2,5),true,(76159/250000)⟩⟩,
    .regular ⟨.polynomial 16,[12,
    101,
    18],⟨areaIndex (1,2,8),true,(30511/100000)⟩⟩,
    .regular ⟨.polynomial 9,[13,
    101,
    8],⟨areaIndex (1,2,9),true,(152363/500000)⟩⟩,
    .regular ⟨.polynomial 13,[113,
    103,
    13],⟨areaIndex (1,3,8),true,(68213/200000)⟩⟩,
    .regular ⟨.polynomial 10,[114,
    103,
    11],⟨areaIndex (1,3,9),true,(62099/200000)⟩⟩,
    .regular ⟨.polynomial 3,[106,
    105,
    14],⟨areaIndex (1,7,8),true,(17053/50000)⟩⟩,
    .regular ⟨.polynomial 4,[77,
    19,
    72],⟨areaIndex (4,6,8),true,(140853/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,8),true,(140853/500000)⟩,
    ⟨areaIndex (1,7,8),true,(17053/50000)⟩,
    ⟨areaIndex (1,3,9),true,(62099/200000)⟩,
    ⟨areaIndex (1,3,8),true,(68213/200000)⟩,
    ⟨areaIndex (1,2,9),true,(152363/500000)⟩,
    ⟨areaIndex (1,2,8),true,(30511/100000)⟩,
    ⟨areaIndex (1,2,5),true,(76159/250000)⟩,
    ⟨areaIndex (0,5,7),true,(157779/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 11,[25,
    87,
    8,
    91,
    134],⟨areaIndex (3,4,7),true,(17739/125000)⟩⟩,
    .regular ⟨.polynomial 5,[132,
    92,
    23,
    0,
    81],⟨areaIndex (0,3,4),true,(14289/100000)⟩⟩,
    .regular ⟨.polynomial 17,[8,
    98,
    7,
    100,
    125],⟨areaIndex (2,5,8),true,(155889/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[21,
    3,
    110,
    100,
    115],⟨areaIndex (2,6,8),true,(23369/250000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    82,
    108,
    93,
    89],⟨areaIndex (1,4,9),true,(111893/1000000)⟩⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [24,
    105] ⟨areaIndex (2,3,6),true,(23261/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[151,
    123,
    142,
    148,
    136,
    1,
    95],⟨areaIndex (4,6,9),true,(95707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[146,
    104,
    139,
    144,
    15,
    108,
    6],⟨areaIndex (3,6,7),true,(24833/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,7),true,(24833/200000)⟩,
    ⟨areaIndex (4,6,9),true,(95707/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(23261/250000)⟩,
    ⟨areaIndex (1,4,9),true,(111893/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(23369/250000)⟩,
    ⟨areaIndex (2,5,8),true,(155889/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(14289/100000)⟩,
    ⟨areaIndex (3,4,7),true,(17739/125000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[132,
    20,
    133,
    135,
    155,
    129,
    12],⟨areaIndex (1,2,6),true,(59319/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[132,
    106,
    122,
    0,
    10,
    102,
    90],⟨areaIndex (6,7,8),true,(31013/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[76,
    23,
    116,
    1,
    153,
    19,
    20],⟨areaIndex (0,5,6),true,(129601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[122,
    95,
    119,
    124,
    13,
    100,
    22],⟨areaIndex (3,6,9),true,(249/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[102,
    90,
    98,
    101,
    115,
    110,
    9],⟨areaIndex (2,5,9),true,(52109/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[103,
    91,
    99,
    102,
    7,
    110,
    9],⟨areaIndex (2,6,9),true,(23273/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[96,
    87,
    92,
    7,
    13,
    6,
    101],⟨areaIndex (3,7,9),true,(103699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[95,
    87,
    93,
    94,
    148,
    22,
    143],⟨areaIndex (0,5,9),true,(23913/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,9),true,(23913/200000)⟩,
    ⟨areaIndex (3,7,9),true,(103699/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(23273/250000)⟩,
    ⟨areaIndex (2,5,9),true,(52109/500000)⟩,
    ⟨areaIndex (3,6,9),true,(249/2000)⟩,
    ⟨areaIndex (0,5,6),true,(129601/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(31013/200000)⟩,
    ⟨areaIndex (1,2,6),true,(59319/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 7,[5,
    153,
    111],⟨areaIndex (0,2,5),true,(315601/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[153,
    144,
    9],⟨areaIndex (0,3,7),true,(62033/200000)⟩⟩,
    .regular ⟨.polynomial 8,[7,
    145,
    94],⟨areaIndex (0,5,7),true,(315601/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[128,
    10,
    114],⟨areaIndex (1,2,5),true,(152319/500000)⟩⟩,
    .regular ⟨.polynomial 16,[11,
    127,
    16],⟨areaIndex (1,2,8),true,(152557/500000)⟩⟩,
    .regular ⟨.polynomial 10,[138,
    127,
    9],⟨areaIndex (1,3,9),true,(621/2000)⟩⟩,
    .regular ⟨.polynomial 18,[126,
    17,
    100],⟨areaIndex (1,4,8),true,(297893/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[131,
    130,
    13],⟨areaIndex (1,7,8),true,(68213/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,7,8),true,(68213/200000)⟩,
    ⟨areaIndex (1,4,8),true,(297893/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(621/2000)⟩,
    ⟨areaIndex (1,2,8),true,(152557/500000)⟩,
    ⟨areaIndex (1,2,5),true,(152319/500000)⟩,
    ⟨areaIndex (0,5,7),true,(315601/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(62033/200000)⟩,
    ⟨areaIndex (0,2,5),true,(315601/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 4,[102,
    17,
    97],⟨areaIndex (4,6,8),true,(281707/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[171,
    2,
    169,
    28,
    144],⟨areaIndex (0,1,8),true,(128537/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[24,
    113,
    8,
    117,
    160],⟨areaIndex (3,4,7),true,(141913/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[7,
    4,
    6,
    141,
    150],⟨areaIndex (1,5,8),true,(40951/250000)⟩⟩,
    .regular ⟨.polynomial 6,[19,
    3,
    135,
    125,
    140],⟨areaIndex (2,6,8),true,(46739/500000)⟩⟩,
    .regular ⟨.polynomial 1,[7,
    107,
    133,
    118,
    114],⟨areaIndex (1,4,9),true,(55947/500000)⟩⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [22,
    130] ⟨areaIndex (2,3,6),true,(18609/200000)⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[97,
    17,
    137,
    22,
    174,
    14,
    15],⟨areaIndex (0,5,6),true,(129611/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6),true,(129611/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(18609/200000)⟩,
    ⟨areaIndex (1,4,9),true,(55947/500000)⟩,
    ⟨areaIndex (2,6,8),true,(46739/500000)⟩,
    ⟨areaIndex (1,5,8),true,(40951/250000)⟩,
    ⟨areaIndex (3,4,7),true,(141913/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(128537/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(281707/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[143,
    116,
    140,
    145,
    10,
    121,
    17],⟨areaIndex (3,6,9),true,(124501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[123,
    111,
    119,
    122,
    179,
    177,
    7],⟨areaIndex (0,1,9),true,(132517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[124,
    112,
    120,
    123,
    152,
    148,
    6],⟨areaIndex (1,5,9),true,(17351/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[125,
    113,
    121,
    124,
    4,
    132,
    6],⟨areaIndex (2,6,9),true,(93093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[116,
    108,
    114,
    115,
    169,
    17,
    164],⟨areaIndex (0,5,9),true,(11957/100000)⟩⟩,
    .regular ⟨.polynomial 7,[5,
    174,
    132],⟨areaIndex (0,2,5),true,(315611/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[6,
    165,
    114],⟨areaIndex (0,5,7),true,(315611/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[156,
    145,
    6],⟨areaIndex (1,3,9),true,(310501/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,9),true,(310501/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(315611/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(315611/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(11957/100000)⟩,
    ⟨areaIndex (2,6,9),true,(93093/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(17351/125000)⟩,
    ⟨areaIndex (0,1,9),true,(132517/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(124501/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[106,
    4,
    146,
    31,
    183,
    2,
    3],⟨areaIndex (0,5,6),true,(129613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[121,
    113,
    119,
    120,
    174,
    2,
    169],⟨areaIndex (0,5,9),true,(29893/250000)⟩⟩,
    .regular ⟨.polynomial 7,[1,
    179,
    137],⟨areaIndex (0,2,5),true,(315613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[109,
    7,
    149,
    34,
    186,
    0,
    1],⟨areaIndex (0,5,6),true,(64807/500000)⟩⟩,
    .regular ⟨.polynomial 7,[0,
    181,
    139],⟨areaIndex (0,2,5),true,(157807/500000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    172,
    121],⟨areaIndex (0,5,7),true,(157807/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,7),true,(157807/500000)⟩,
    ⟨areaIndex (0,2,5),true,(157807/500000)⟩,
    ⟨areaIndex (0,5,6),true,(64807/500000)⟩,
    ⟨areaIndex (0,2,5),true,(315613/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(29893/250000)⟩,
    ⟨areaIndex (0,5,6),true,(129613/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def bounds : List Endpoint := state14

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage134Coordinates.final_holds S ht hg
  have hs := Context50.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed75 S ht hg hbox hs,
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
  exact h15

theorem bound10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,2,4),true,(30997/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound197 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (4,6,7),true,(62407/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound237 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (4,6,9),false,(255019/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound253 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound265 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (7,8,9),false,(15143/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound410 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,3,8),true,(68213/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound439 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,2,6),true,(59319/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound440 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (6,7,8),true,(31013/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound448 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (2,5,9),true,(52109/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (3,7,9),true,(103699/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound458 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,3,7),true,(62033/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound463 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,2,5),true,(152319/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound469 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,7,8),true,(68213/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (4,6,8),true,(281707/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound474 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (3,4,7),true,(141913/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound481 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (2,6,8),true,(46739/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound482 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,4,9),true,(55947/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound484 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (2,3,6),true,(18609/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound491 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,1,9),true,(132517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound494 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,5,9),true,(17351/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound505 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (1,3,9),true,(310501/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound515 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,5,9),true,(29893/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound518 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,5,6),true,(64807/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound519 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,2,5),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound520 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context50.given) :
    (⟨areaIndex (0,5,7),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage134Areas
