module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage97Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 98 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Areas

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
local notation "facts" => Context35.facts

theorem previous97 (hg : AllHold (SFact.Holds W) Context35.given) :
    AllHold (SFact.Holds W) Context34.given := by
  have hn : Context34.given.all (Context35.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(306519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (306519/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(231883338989/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (231883338989/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(583632947833/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (583632947833/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(306519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (306519/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(173519652127/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (173519652127/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(126052093947/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (126052093947/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(154451/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound24 S ht (previous97 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(125590183227/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (125590183227/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(290102471451/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (290102471451/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),false,(56170304591/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,6) false false [((1),[5,6]),
    ((-1),[0,6])] (56170304591/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(8167/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound84 S ht (previous97 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(155333/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound86 S ht (previous97 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(745297438033/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (745297438033/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(24777/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound118 S ht (previous97 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),false,(77336099381/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,4) true false [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])] (77336099381/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(178893773819/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (178893773819/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),false,(141209352739/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,7) false false [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2])] (141209352739/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),false,(721/1000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,8) false false [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])] (721/1000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),false,(108323517189/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,5) true false [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((1),[])] (108323517189/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(208989613103/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (208989613103/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(565233/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (565233/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(18594564013/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (18594564013/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given)
    (hbox : Box.Holds Stage98Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(132205747/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (132205747/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

def seeds : List Endpoint := [⟨areaIndex (4,5,8),false,(132205747/500000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(18594564013/100000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(565233/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(208989613103/500000000000)⟩,
    ⟨areaIndex (3,4,5),false,(108323517189/250000000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),false,(721/1000)⟩,
    ⟨areaIndex (2,4,7),false,(141209352739/250000000000)⟩,
    ⟨areaIndex (2,3,8),false,(178893773819/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),false,(77336099381/125000000000)⟩,
    ⟨areaIndex (2,3,4),true,(24777/200000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(745297438033/1000000000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(155333/500000)⟩,
    ⟨areaIndex (1,3,4),true,(8167/50000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),false,(56170304591/250000000000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(290102471451/500000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),false,(125590183227/250000000000)⟩,
    ⟨areaIndex (0,2,7),true,(154451/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(126052093947/250000000000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,4),false,(173519652127/250000000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),false,(306519/500000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,8),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),false,(583632947833/1000000000000)⟩,
    ⟨areaIndex (0,1,7),true,(279/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(231883338989/500000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,3),false,(306519/500000)⟩]

def relation0 : Relation := .plucker ⟨4,0,1,3,8⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,3,4,7⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def terms7 : SignedPoly := [((1),[(4,5,8)]),
    ((-1),[(3,5,8)]),
    ((-279/625),[])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,5,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms8 : SignedPoly := [((1),[(4,7,8)]),
    ((-1),[(3,7,8)]),
    ((-279/625),[])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,7,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[(0,1,7),
    (0,1,4)]),
    ((-1023/1000),[(0,1,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((-1),[(3,4,8),
    (2,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(2,4,8)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((-1),[(3,4,8),
    (0,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation12 : Relation := .affine (0,1,6,8)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,2,3,6)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,2,6,7)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,2,6,8)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,3,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (1,4,5,6)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨4,0,1,7,8⟩
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨0,2,3,4,5⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨4,0,2,3,8⟩
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨2,0,3,7,8⟩
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨7,0,2,4,8⟩
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨0,2,3,4,7⟩
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨8,0,2,3,4⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨6,0,2,4,5⟩
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,2,4,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def terms30 : SignedPoly := [((1),[(0,2,3),
    (0,2,5)]),
    ((-1023/1000),[(0,2,3)]),
    ((1023/1000),[(2,3,5)])]
def clause30 : Clause := [(terms30.index facts).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 4) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨1,0,4,6,8⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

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
    clause21,
    clause22,
    clause23,
    clause24,
    clause25,
    clause26,
    clause27,
    clause28,
    clause29,
    clause30,
    clause31,
    clause32]

def steps0 : List Step := [.regular ⟨.polynomial 0,[55,
    6,
    34,
    27,
    20],⟨areaIndex (0,3,4),true,(15603/125000)⟩⟩,
    .regular ⟨.polynomial 1,[48,
    16,
    43,
    18,
    49],⟨areaIndex (2,4,7),true,(104749/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[51,
    8,
    1,
    16,
    39],⟨areaIndex (2,3,4),true,(154169/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[29,
    9,
    26,
    12,
    7],⟨areaIndex (1,3,4),true,(84323/500000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    5,
    26,
    10,
    12],⟨areaIndex (1,4,8),true,(107923/500000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    6,
    27,
    11,
    25],⟨areaIndex (3,4,5),true,(62743/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    9,
    30,
    12,
    13],⟨areaIndex (1,3,8),true,(249/2500)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    10,
    22,
    13,
    14],⟨areaIndex (2,3,8),true,(96379/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,8),true,(96379/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(249/2500)⟩,
    ⟨areaIndex (3,4,5),true,(62743/500000)⟩,
    ⟨areaIndex (1,4,8),true,(107923/500000)⟩,
    ⟨areaIndex (1,3,4),true,(84323/500000)⟩,
    ⟨areaIndex (2,3,4),true,(154169/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(104749/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(15603/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[8],⟨areaIndex (3,5,8),true,(45497/250000)⟩⟩,
    .regular ⟨.polynomial 8,[11],⟨areaIndex (4,7,8),true,(130227/500000)⟩⟩,
    .support 9 ⟨areaIndex (0,1,7),areaIndex (0,1,4),areaIndex (1,4,7),(1023/1000)⟩ [62,
    64] ⟨areaIndex (1,4,7),true,(76259/500000)⟩,
    .support 10 ⟨areaIndex (3,4,8),areaIndex (2,3,8),areaIndex (2,4,8),(1023/1000)⟩ [17,
    24] ⟨areaIndex (2,4,8),true,(181421/1000000)⟩,
    .support 11 ⟨areaIndex (3,4,8),areaIndex (0,3,8),areaIndex (0,4,8),(1023/1000)⟩ [18,
    49] ⟨areaIndex (0,4,8),true,(60381/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[69,
    38,
    51,
    66,
    49,
    35,
    7],⟨areaIndex (4,5,6),true,(25229/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[68,
    35,
    49,
    67,
    64,
    9],⟨areaIndex (1,6,8),true,(3101/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[69,
    36,
    50,
    68,
    64,
    45,
    12],⟨areaIndex (2,3,6),true,(28513/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,6),true,(28513/200000)⟩,
    ⟨areaIndex (1,6,8),true,(3101/31250)⟩,
    ⟨areaIndex (4,5,6),true,(25229/200000)⟩,
    ⟨areaIndex (0,4,8),true,(60381/500000)⟩,
    ⟨areaIndex (2,4,8),true,(181421/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(76259/500000)⟩,
    ⟨areaIndex (4,7,8),true,(130227/500000)⟩,
    ⟨areaIndex (3,5,8),true,(45497/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[70,
    37,
    51,
    69,
    58,
    45,
    14],⟨areaIndex (2,6,7),true,(138651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[71,
    38,
    52,
    70,
    57,
    45,
    5],⟨areaIndex (2,6,8),true,(14803/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[69,
    36,
    50,
    71,
    57,
    44,
    23],⟨areaIndex (3,5,6),true,(31921/250000)⟩⟩,
    .regular ⟨.polynomial 12,[72,
    50,
    4],⟨areaIndex (0,1,8),true,(17827/62500)⟩⟩,
    .regular ⟨.polynomial 13,[58,
    63,
    4],⟨areaIndex (0,2,3),true,(65713/200000)⟩⟩,
    .regular ⟨.polynomial 14,[64,
    53,
    4],⟨areaIndex (0,2,7),true,(324651/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[65,
    53,
    4],⟨areaIndex (0,2,8),true,(33403/100000)⟩⟩,
    .regular ⟨.polynomial 16,[42,
    48,
    4],⟨areaIndex (1,3,5),true,(78421/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,5),true,(78421/250000)⟩,
    ⟨areaIndex (0,2,8),true,(33403/100000)⟩,
    ⟨areaIndex (0,2,7),true,(324651/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(65713/200000)⟩,
    ⟨areaIndex (0,1,8),true,(17827/62500)⟩,
    ⟨areaIndex (3,5,6),true,(31921/250000)⟩,
    ⟨areaIndex (2,6,8),true,(14803/100000)⟩,
    ⟨areaIndex (2,6,7),true,(138651/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 17,[43,
    45,
    10],⟨areaIndex (1,4,5),true,(62429/200000)⟩⟩,
    .regular ⟨.polynomial 0,[80,
    31,
    12,
    21,
    45],⟨areaIndex (0,3,4),true,(16471/125000)⟩⟩,
    .regular ⟨.polynomial 18,[81,
    16,
    13,
    15,
    46],⟨areaIndex (0,4,7),true,(122213/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[6,
    63,
    72,
    1,
    73],⟨areaIndex (0,3,5),true,(96991/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[75,
    43,
    6,
    25,
    76],⟨areaIndex (2,4,7),true,(123969/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    35,
    3,
    21,
    45],⟨areaIndex (0,3,8),true,(84347/500000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    36,
    4,
    22,
    67],⟨areaIndex (2,3,4),true,(179883/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[78,
    37,
    18,
    0,
    42],⟨areaIndex (0,3,4),true,(138091/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4),true,(138091/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(179883/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(84347/500000)⟩,
    ⟨areaIndex (2,4,7),true,(123969/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(96991/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(122213/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(16471/125000)⟩,
    ⟨areaIndex (1,4,5),true,(62429/200000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 21,[10,
    24,
    9,
    47,
    80],⟨areaIndex (2,7,8),true,(101713/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[12,
    36,
    3,
    48,
    46],⟨areaIndex (0,3,7),true,(32313/250000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    24,
    7,
    1,
    46],⟨areaIndex (0,7,8),true,(42927/250000)⟩⟩,
    .regular ⟨.polynomial 24,[78,
    0,
    12,
    67,
    76],⟨areaIndex (0,6,8),true,(749/8000)⟩⟩,
    .regular ⟨.polynomial 3,[12,
    42,
    29,
    30,
    40],⟨areaIndex (1,3,4),true,(88473/500000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    38,
    12,
    43,
    45],⟨areaIndex (1,4,8),true,(23897/100000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    39,
    13,
    44,
    58],⟨areaIndex (3,4,5),true,(13893/100000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    42,
    63,
    45,
    46],⟨areaIndex (1,3,8),true,(101447/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,3,8),true,(101447/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(13893/100000)⟩,
    ⟨areaIndex (1,4,8),true,(23897/100000)⟩,
    ⟨areaIndex (1,3,4),true,(88473/500000)⟩,
    ⟨areaIndex (0,6,8),true,(749/8000)⟩,
    ⟨areaIndex (0,7,8),true,(42927/250000)⟩,
    ⟨areaIndex (0,3,7),true,(32313/250000)⟩,
    ⟨areaIndex (2,7,8),true,(101713/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 25,[15,
    30,
    29,
    41,
    60],⟨areaIndex (4,5,7),true,(64057/500000)⟩⟩,
    .regular ⟨.polynomial 6,[10,
    44,
    56,
    47,
    48],⟨areaIndex (2,3,8),true,(102101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[96,
    63,
    77,
    95,
    22,
    4],⟨areaIndex (1,6,8),true,(105119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[97,
    64,
    78,
    96,
    22,
    73,
    12],⟨areaIndex (2,3,6),true,(157661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[98,
    65,
    79,
    97,
    22,
    73,
    15],⟨areaIndex (2,6,7),true,(145663/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[99,
    66,
    80,
    98,
    22,
    73,
    33],⟨areaIndex (2,6,8),true,(31813/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[97,
    64,
    78,
    99,
    18,
    22,
    51],⟨areaIndex (3,5,6),true,(128801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[98,
    65,
    79,
    100,
    83,
    22,
    6],⟨areaIndex (4,5,6),true,(26703/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,6),true,(26703/200000)⟩,
    ⟨areaIndex (3,5,6),true,(128801/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(31813/200000)⟩,
    ⟨areaIndex (2,6,7),true,(145663/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(157661/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(105119/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(102101/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(64057/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 12,[101,
    12,
    5],⟨areaIndex (0,1,8),true,(9117/31250)⟩⟩,
    .regular ⟨.polynomial 13,[87,
    92,
    5],⟨areaIndex (0,2,3),true,(343661/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[93,
    82,
    5],⟨areaIndex (0,2,7),true,(331663/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[94,
    15,
    5],⟨areaIndex (0,2,8),true,(34569/100000)⟩⟩,
    .regular ⟨.polynomial 16,[71,
    77,
    5],⟨areaIndex (1,3,5),true,(314801/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[72,
    74,
    5],⟨areaIndex (1,4,5),true,(63903/200000)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    90,
    99,
    22,
    100],⟨areaIndex (0,3,5),true,(25389/250000)⟩⟩,
    .regular ⟨.polynomial 26,[102,
    21,
    4,
    23,
    103],⟨areaIndex (0,4,7),true,(133533/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,7),true,(133533/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(25389/250000)⟩,
    ⟨areaIndex (1,4,5),true,(63903/200000)⟩,
    ⟨areaIndex (1,3,5),true,(314801/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(34569/100000)⟩,
    ⟨areaIndex (0,2,7),true,(331663/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(343661/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(9117/31250)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 1,[103,
    71,
    5,
    25,
    104],⟨areaIndex (2,4,7),true,(34911/250000)⟩⟩,
    .regular ⟨.polynomial 2,[7,
    63,
    25,
    15,
    73],⟨areaIndex (0,3,8),true,(44441/250000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    64,
    26,
    16,
    95],⟨areaIndex (2,3,4),true,(94777/500000)⟩⟩,
    .regular ⟨.polynomial 20,[106,
    65,
    46,
    0,
    70],⟨areaIndex (0,3,4),true,(139711/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    66,
    47,
    18,
    97],⟨areaIndex (2,4,8),true,(187481/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    19,
    9,
    76,
    109],⟨areaIndex (2,7,8),true,(673/6250)⟩⟩,
    .regular ⟨.polynomial 22,[12,
    65,
    4,
    77,
    75],⟨areaIndex (0,3,7),true,(67767/500000)⟩⟩,
    .regular ⟨.polynomial 28,[106,
    15,
    98,
    73,
    96],⟨areaIndex (2,4,6),true,(93759/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,6),true,(93759/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(67767/500000)⟩,
    ⟨areaIndex (2,7,8),true,(673/6250)⟩,
    ⟨areaIndex (2,4,8),true,(187481/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(139711/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(94777/500000)⟩,
    ⟨areaIndex (0,3,8),true,(44441/250000)⟩,
    ⟨areaIndex (2,4,7),true,(34911/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 23,[13,
    54,
    8,
    2,
    76],⟨areaIndex (0,7,8),true,(17839/100000)⟩⟩,
    .regular ⟨.polynomial 24,[108,
    0,
    13,
    97,
    106],⟨areaIndex (0,6,8),true,(4851/50000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    72,
    26,
    27,
    70],⟨areaIndex (1,3,4),true,(180321/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    68,
    13,
    73,
    75],⟨areaIndex (1,4,8),true,(6111/25000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    69,
    14,
    74,
    88],⟨areaIndex (3,4,5),true,(14211/100000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    72,
    93,
    75,
    76],⟨areaIndex (1,3,8),true,(51099/500000)⟩⟩,
    .regular ⟨.polynomial 25,[16,
    60,
    59,
    71,
    90],⟨areaIndex (4,5,7),true,(13069/100000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    74,
    86,
    77,
    78],⟨areaIndex (2,3,8),true,(26063/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,8),true,(26063/250000)⟩,
    ⟨areaIndex (4,5,7),true,(13069/100000)⟩,
    ⟨areaIndex (1,3,8),true,(51099/500000)⟩,
    ⟨areaIndex (3,4,5),true,(14211/100000)⟩,
    ⟨areaIndex (1,4,8),true,(6111/25000)⟩,
    ⟨areaIndex (1,3,4),true,(180321/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(4851/50000)⟩,
    ⟨areaIndex (0,7,8),true,(17839/100000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[126,
    93,
    107,
    125,
    23,
    4],⟨areaIndex (1,6,8),true,(107521/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[127,
    94,
    108,
    126,
    23,
    103,
    14],⟨areaIndex (2,3,6),true,(162627/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[128,
    95,
    109,
    127,
    23,
    103,
    17],⟨areaIndex (2,6,7),true,(150213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[129,
    96,
    110,
    128,
    23,
    103,
    14],⟨areaIndex (2,6,8),true,(81309/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[127,
    94,
    108,
    129,
    21,
    23,
    81],⟨areaIndex (3,5,6),true,(64853/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[128,
    95,
    109,
    130,
    113,
    23,
    6],⟨areaIndex (4,5,6),true,(1351/10000)⟩⟩,
    .regular ⟨.polynomial 12,[131,
    12,
    5],⟨areaIndex (0,1,8),true,(297541/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[117,
    122,
    5],⟨areaIndex (0,2,3),true,(348627/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,3),true,(348627/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(297541/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(1351/10000)⟩,
    ⟨areaIndex (3,5,6),true,(64853/500000)⟩,
    ⟨areaIndex (2,6,8),true,(81309/500000)⟩,
    ⟨areaIndex (2,6,7),true,(150213/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(162627/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(107521/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 29,[115,
    123,
    16],⟨areaIndex (0,2,4),true,(279759/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[124,
    113,
    6],⟨areaIndex (0,2,7),true,(336213/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[125,
    16,
    6],⟨areaIndex (0,2,8),true,(176319/500000)⟩⟩,
    .regular ⟨.polynomial 16,[102,
    108,
    6],⟨areaIndex (1,3,5),true,(157853/500000)⟩⟩,
    .regular ⟨.polynomial 17,[103,
    105,
    6],⟨areaIndex (1,4,5),true,(3211/10000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    121,
    130,
    25,
    131],⟨areaIndex (0,3,5),true,(12859/125000)⟩⟩,
    .regular ⟨.polynomial 26,[5,
    23,
    4,
    26,
    134],⟨areaIndex (0,4,7),true,(138473/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    102,
    5,
    28,
    135],⟨areaIndex (2,4,7),true,(73199/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,7),true,(73199/500000)⟩,
    ⟨areaIndex (0,4,7),true,(138473/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(12859/125000)⟩,
    ⟨areaIndex (1,4,5),true,(3211/10000)⟩,
    ⟨areaIndex (1,3,5),true,(157853/500000)⟩,
    ⟨areaIndex (0,2,8),true,(176319/500000)⟩,
    ⟨areaIndex (0,2,7),true,(336213/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(279759/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 2,[8,
    94,
    28,
    16,
    104],⟨areaIndex (0,3,8),true,(45189/250000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    95,
    29,
    17,
    126],⟨areaIndex (2,3,4),true,(38549/200000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    96,
    77,
    0,
    101],⟨areaIndex (0,3,4),true,(140539/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    97,
    78,
    19,
    128],⟨areaIndex (2,4,8),true,(191269/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    20,
    9,
    107,
    140],⟨areaIndex (2,7,8),true,(6917/62500)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    96,
    4,
    108,
    106],⟨areaIndex (0,3,7),true,(68801/500000)⟩⟩,
    .regular ⟨.polynomial 28,[137,
    16,
    129,
    104,
    127],⟨areaIndex (2,4,6),true,(18883/200000)⟩⟩,
    .regular ⟨.polynomial 23,[13,
    85,
    8,
    2,
    107],⟨areaIndex (0,7,8),true,(45541/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,8),true,(45541/250000)⟩,
    ⟨areaIndex (2,4,6),true,(18883/200000)⟩,
    ⟨areaIndex (0,3,7),true,(68801/500000)⟩,
    ⟨areaIndex (2,7,8),true,(6917/62500)⟩,
    ⟨areaIndex (2,4,8),true,(191269/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(140539/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(38549/200000)⟩,
    ⟨areaIndex (0,3,8),true,(45189/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 24,[139,
    0,
    13,
    128,
    137],⟨areaIndex (0,6,8),true,(19801/200000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    103,
    27,
    28,
    101],⟨areaIndex (1,3,4),true,(181527/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    99,
    13,
    104,
    106],⟨areaIndex (1,4,8),true,(245719/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    100,
    14,
    105,
    119],⟨areaIndex (3,4,5),true,(71427/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    103,
    124,
    106,
    107],⟨areaIndex (1,3,8),true,(51233/500000)⟩⟩,
    .regular ⟨.polynomial 25,[16,
    91,
    90,
    102,
    121],⟨areaIndex (4,5,7),true,(32811/250000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    105,
    117,
    108,
    109],⟨areaIndex (2,3,8),true,(52481/500000)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [23,
    147] ⟨areaIndex (2,3,5),true,(88399/500000)⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,5),true,(88399/500000)⟩,
    ⟨areaIndex (2,3,8),true,(52481/500000)⟩,
    ⟨areaIndex (4,5,7),true,(32811/250000)⟩,
    ⟨areaIndex (1,3,8),true,(51233/500000)⟩,
    ⟨areaIndex (3,4,5),true,(71427/500000)⟩,
    ⟨areaIndex (1,4,8),true,(245719/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(181527/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(19801/200000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[158,
    125,
    139,
    157,
    25,
    5],⟨areaIndex (1,6,8),true,(5447/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[159,
    126,
    140,
    158,
    25,
    135,
    15],⟨areaIndex (2,3,6),true,(164263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[160,
    127,
    141,
    159,
    24,
    135,
    18],⟨areaIndex (2,6,7),true,(152479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[161,
    128,
    142,
    160,
    24,
    135,
    15],⟨areaIndex (2,6,8),true,(164771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[159,
    126,
    140,
    161,
    22,
    24,
    113],⟨areaIndex (3,5,6),true,(6503/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[160,
    127,
    141,
    162,
    145,
    24,
    7],⟨areaIndex (4,5,6),true,(135441/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[163,
    13,
    5],⟨areaIndex (0,1,8),true,(60189/200000)⟩⟩,
    .regular ⟨.polynomial 13,[149,
    154,
    5],⟨areaIndex (0,2,3),true,(350263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,3),true,(350263/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(60189/200000)⟩,
    ⟨areaIndex (4,5,6),true,(135441/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(6503/50000)⟩,
    ⟨areaIndex (2,6,8),true,(164771/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(152479/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(164263/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(5447/50000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 29,[147,
    155,
    17],⟨areaIndex (0,2,4),true,(56083/200000)⟩⟩,
    .regular ⟨.polynomial 14,[156,
    145,
    6],⟨areaIndex (0,2,7),true,(338479/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[157,
    17,
    6],⟨areaIndex (0,2,8),true,(44597/125000)⟩⟩,
    .regular ⟨.polynomial 16,[134,
    140,
    6],⟨areaIndex (1,3,5),true,(15803/50000)⟩⟩,
    .regular ⟨.polynomial 17,[135,
    137,
    6],⟨areaIndex (1,4,5),true,(321441/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    153,
    162,
    26,
    163],⟨areaIndex (0,3,5),true,(1616/15625)⟩⟩,
    .regular ⟨.polynomial 26,[5,
    24,
    4,
    27,
    166],⟨areaIndex (0,4,7),true,(70269/500000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    134,
    5,
    29,
    167],⟨areaIndex (2,4,7),true,(931/6250)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,4,7),true,(931/6250)⟩,
    ⟨areaIndex (0,4,7),true,(70269/500000)⟩,
    ⟨areaIndex (0,3,5),true,(1616/15625)⟩,
    ⟨areaIndex (1,4,5),true,(321441/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(15803/50000)⟩,
    ⟨areaIndex (0,2,8),true,(44597/125000)⟩,
    ⟨areaIndex (0,2,7),true,(338479/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(56083/200000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 2,[8,
    126,
    29,
    17,
    136],⟨areaIndex (0,3,8),true,(36359/200000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    127,
    30,
    18,
    158],⟨areaIndex (2,3,4),true,(193853/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    128,
    109,
    0,
    133],⟨areaIndex (0,3,4),true,(140979/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    129,
    110,
    20,
    160],⟨areaIndex (2,4,8),true,(193407/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    21,
    9,
    139,
    172],⟨areaIndex (2,7,8),true,(112077/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    128,
    4,
    140,
    138],⟨areaIndex (0,3,7),true,(69149/500000)⟩⟩,
    .regular ⟨.polynomial 28,[169,
    16,
    161,
    136,
    159],⟨areaIndex (2,4,6),true,(23639/250000)⟩⟩,
    .regular ⟨.polynomial 23,[13,
    117,
    8,
    2,
    139],⟨areaIndex (0,7,8),true,(183963/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,7,8),true,(183963/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(23639/250000)⟩,
    ⟨areaIndex (0,3,7),true,(69149/500000)⟩,
    ⟨areaIndex (2,7,8),true,(112077/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(193407/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(140979/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(193853/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(36359/200000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 24,[171,
    0,
    13,
    160,
    169],⟨areaIndex (0,6,8),true,(12513/125000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    135,
    28,
    29,
    133],⟨areaIndex (1,3,4),true,(11369/62500)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    131,
    13,
    136,
    138],⟨areaIndex (1,4,8),true,(12301/50000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    132,
    14,
    137,
    151],⟨areaIndex (3,4,5),true,(35757/250000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    135,
    156,
    138,
    139],⟨areaIndex (1,3,8),true,(2051/20000)⟩⟩,
    .regular ⟨.polynomial 25,[16,
    123,
    122,
    134,
    153],⟨areaIndex (4,5,7),true,(131363/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    137,
    149,
    140,
    141],⟨areaIndex (2,3,8),true,(105209/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    138,
    150,
    126,
    148],⟨areaIndex (3,5,7),true,(93259/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,5,7),true,(93259/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(105209/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(131363/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(2051/20000)⟩,
    ⟨areaIndex (3,4,5),true,(35757/250000)⟩,
    ⟨areaIndex (1,4,8),true,(12301/50000)⟩,
    ⟨areaIndex (1,3,4),true,(11369/62500)⟩,
    ⟨areaIndex (0,6,8),true,(12513/125000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [24,
    180] ⟨areaIndex (2,3,5),true,(44407/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[191,
    158,
    172,
    190,
    26,
    6],⟨areaIndex (1,6,8),true,(109683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[192,
    159,
    173,
    191,
    26,
    168,
    16],⟨areaIndex (2,3,6),true,(164813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[193,
    160,
    174,
    192,
    25,
    168,
    19],⟨areaIndex (2,6,7),true,(19181/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[194,
    161,
    175,
    193,
    25,
    168,
    16],⟨areaIndex (2,6,8),true,(16603/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[192,
    159,
    173,
    194,
    23,
    25,
    5],⟨areaIndex (3,5,6),true,(130381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[193,
    160,
    174,
    195,
    178,
    25,
    8],⟨areaIndex (4,5,6),true,(67757/500000)⟩⟩,
    .regular ⟨.polynomial 12,[196,
    14,
    5],⟨areaIndex (0,1,8),true,(302787/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,1,8),true,(302787/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(67757/500000)⟩,
    ⟨areaIndex (3,5,6),true,(130381/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(16603/100000)⟩,
    ⟨areaIndex (2,6,7),true,(19181/125000)⟩,
    ⟨areaIndex (2,3,6),true,(164813/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(109683/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(44407/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 13,[182,
    187,
    5],⟨areaIndex (0,2,3),true,(350813/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[180,
    188,
    18],⟨areaIndex (0,2,4),true,(70139/250000)⟩⟩,
    .regular ⟨.polynomial 14,[189,
    178,
    6],⟨areaIndex (0,2,7),true,(42431/125000)⟩⟩,
    .regular ⟨.polynomial 15,[190,
    18,
    6],⟨areaIndex (0,2,8),true,(179567/500000)⟩⟩,
    .regular ⟨.polynomial 16,[167,
    173,
    6],⟨areaIndex (1,3,5),true,(316381/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[168,
    170,
    6],⟨areaIndex (1,4,5),true,(160757/500000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    186,
    195,
    27,
    196],⟨areaIndex (0,3,5),true,(4147/40000)⟩⟩,
    .regular ⟨.polynomial 26,[5,
    25,
    4,
    28,
    199],⟨areaIndex (0,4,7),true,(141353/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,7),true,(141353/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(4147/40000)⟩,
    ⟨areaIndex (1,4,5),true,(160757/500000)⟩,
    ⟨areaIndex (1,3,5),true,(316381/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(179567/500000)⟩,
    ⟨areaIndex (0,2,7),true,(42431/125000)⟩,
    ⟨areaIndex (0,2,4),true,(70139/250000)⟩,
    ⟨areaIndex (0,2,3),true,(350813/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 1,[6,
    167,
    5,
    30,
    200],⟨areaIndex (2,4,7),true,(1499/10000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    159,
    30,
    18,
    169],⟨areaIndex (0,3,8),true,(91087/500000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    160,
    31,
    19,
    191],⟨areaIndex (2,3,4),true,(194257/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    161,
    142,
    0,
    166],⟨areaIndex (0,3,4),true,(141101/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    162,
    143,
    21,
    193],⟨areaIndex (2,4,8),true,(6081/31250)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    22,
    9,
    172,
    205],⟨areaIndex (2,7,8),true,(112737/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    161,
    4,
    173,
    171],⟨areaIndex (0,3,7),true,(138539/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[202,
    16,
    194,
    169,
    192],⟨areaIndex (2,4,6),true,(47293/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,6),true,(47293/500000)⟩,
    ⟨areaIndex (0,3,7),true,(138539/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(112737/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(6081/31250)⟩,
    ⟨areaIndex (0,3,4),true,(141101/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(194257/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(91087/500000)⟩,
    ⟨areaIndex (2,4,7),true,(1499/10000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 23,[13,
    150,
    8,
    2,
    172],⟨areaIndex (0,7,8),true,(5773/31250)⟩⟩,
    .regular ⟨.polynomial 24,[204,
    0,
    13,
    193,
    202],⟨areaIndex (0,6,8),true,(25171/250000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    168,
    29,
    30,
    166],⟨areaIndex (1,3,4),true,(36423/200000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    164,
    13,
    169,
    171],⟨areaIndex (1,4,8),true,(7691/31250)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    165,
    14,
    170,
    184],⟨areaIndex (3,4,5),true,(71541/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    168,
    189,
    171,
    172],⟨areaIndex (1,3,8),true,(102597/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[16,
    156,
    155,
    167,
    186],⟨areaIndex (4,5,7),true,(32847/250000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    170,
    182,
    173,
    174],⟨areaIndex (2,3,8),true,(105299/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,8),true,(105299/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(32847/250000)⟩,
    ⟨areaIndex (1,3,8),true,(102597/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(71541/500000)⟩,
    ⟨areaIndex (1,4,8),true,(7691/31250)⟩,
    ⟨areaIndex (1,3,4),true,(36423/200000)⟩,
    ⟨areaIndex (0,6,8),true,(25171/250000)⟩,
    ⟨areaIndex (0,7,8),true,(5773/31250)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 31,[31,
    171,
    183,
    159,
    181],⟨areaIndex (3,5,7),true,(3739/40000)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [24,
    213] ⟨areaIndex (2,3,5),true,(88953/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[224,
    191,
    205,
    223,
    26,
    6],⟨areaIndex (1,6,8),true,(110071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[225,
    192,
    206,
    224,
    26,
    201,
    16],⟨areaIndex (2,3,6),true,(41251/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[226,
    193,
    207,
    225,
    25,
    201,
    19],⟨areaIndex (2,6,7),true,(15383/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[227,
    194,
    208,
    226,
    25,
    201,
    16],⟨areaIndex (2,6,8),true,(8337/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[225,
    192,
    206,
    227,
    23,
    25,
    5],⟨areaIndex (3,5,6),true,(130619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[226,
    193,
    207,
    228,
    211,
    25,
    8],⟨areaIndex (4,5,6),true,(135529/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,5,6),true,(135529/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(130619/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(8337/50000)⟩,
    ⟨areaIndex (2,6,7),true,(15383/100000)⟩,
    ⟨areaIndex (2,3,6),true,(41251/250000)⟩,
    ⟨areaIndex (1,6,8),true,(110071/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(88953/500000)⟩,
    ⟨areaIndex (3,5,7),true,(3739/40000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 12,[229,
    14,
    5],⟨areaIndex (0,1,8),true,(60751/200000)⟩⟩,
    .regular ⟨.polynomial 13,[215,
    220,
    5],⟨areaIndex (0,2,3),true,(87751/250000)⟩⟩,
    .regular ⟨.polynomial 29,[213,
    221,
    18],⟨areaIndex (0,2,4),true,(140293/500000)⟩⟩,
    .regular ⟨.polynomial 14,[222,
    211,
    6],⟨areaIndex (0,2,7),true,(33983/100000)⟩⟩,
    .regular ⟨.polynomial 15,[223,
    18,
    6],⟨areaIndex (0,2,8),true,(45053/125000)⟩⟩,
    .regular ⟨.polynomial 16,[200,
    206,
    6],⟨areaIndex (1,3,5),true,(316619/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[201,
    203,
    6],⟨areaIndex (1,4,5),true,(321529/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    219,
    228,
    27,
    229],⟨areaIndex (0,3,5),true,(103749/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,5),true,(103749/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(321529/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(316619/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(45053/125000)⟩,
    ⟨areaIndex (0,2,7),true,(33983/100000)⟩,
    ⟨areaIndex (0,2,4),true,(140293/500000)⟩,
    ⟨areaIndex (0,2,3),true,(87751/250000)⟩,
    ⟨areaIndex (0,1,8),true,(60751/200000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 26,[5,
    25,
    4,
    28,
    232],⟨areaIndex (0,4,7),true,(70813/500000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    200,
    5,
    30,
    233],⟨areaIndex (2,4,7),true,(150249/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    192,
    30,
    18,
    202],⟨areaIndex (0,3,8),true,(182301/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    193,
    31,
    19,
    224],⟨areaIndex (2,3,4),true,(194393/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    194,
    175,
    0,
    199],⟨areaIndex (0,3,4),true,(28227/200000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    195,
    176,
    21,
    226],⟨areaIndex (2,4,8),true,(195231/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    22,
    9,
    205,
    238],⟨areaIndex (2,7,8),true,(14131/125000)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    194,
    4,
    206,
    204],⟨areaIndex (0,3,7),true,(69311/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,3,7),true,(69311/500000)⟩,
    ⟨areaIndex (2,7,8),true,(14131/125000)⟩,
    ⟨areaIndex (2,4,8),true,(195231/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(28227/200000)⟩,
    ⟨areaIndex (2,3,4),true,(194393/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(182301/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(150249/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(70813/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 28,[235,
    16,
    227,
    202,
    225],⟨areaIndex (2,4,6),true,(1478/15625)⟩⟩,
    .regular ⟨.polynomial 23,[13,
    183,
    8,
    2,
    205],⟨areaIndex (0,7,8),true,(37009/200000)⟩⟩,
    .regular ⟨.polynomial 24,[237,
    0,
    13,
    226,
    235],⟨areaIndex (0,6,8),true,(5049/50000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    201,
    29,
    30,
    199],⟨areaIndex (1,3,4),true,(91127/500000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    197,
    13,
    202,
    204],⟨areaIndex (1,4,8),true,(30769/125000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    198,
    14,
    203,
    217],⟨areaIndex (3,4,5),true,(28621/200000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    201,
    222,
    204,
    205],⟨areaIndex (1,3,8),true,(25657/250000)⟩⟩,
    .regular ⟨.polynomial 25,[16,
    189,
    188,
    200,
    219],⟨areaIndex (4,5,7),true,(65697/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,7),true,(65697/500000)⟩,
    ⟨areaIndex (1,3,8),true,(25657/250000)⟩,
    ⟨areaIndex (3,4,5),true,(28621/200000)⟩,
    ⟨areaIndex (1,4,8),true,(30769/125000)⟩,
    ⟨areaIndex (1,3,4),true,(91127/500000)⟩,
    ⟨areaIndex (0,6,8),true,(5049/50000)⟩,
    ⟨areaIndex (0,7,8),true,(37009/200000)⟩,
    ⟨areaIndex (2,4,6),true,(1478/15625)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 6,[12,
    203,
    215,
    206,
    207],⟨areaIndex (2,3,8),true,(105329/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    204,
    216,
    192,
    214],⟨areaIndex (3,5,7),true,(93547/1000000)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [24,
    246] ⟨areaIndex (2,3,5),true,(178003/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[257,
    224,
    238,
    256,
    26,
    6],⟨areaIndex (1,6,8),true,(110273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[258,
    225,
    239,
    257,
    26,
    234,
    16],⟨areaIndex (2,3,6),true,(16507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[259,
    226,
    240,
    258,
    25,
    234,
    19],⟨areaIndex (2,6,7),true,(153977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[260,
    227,
    241,
    259,
    25,
    234,
    16],⟨areaIndex (2,6,8),true,(167127/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[258,
    225,
    239,
    260,
    23,
    25,
    5],⟨areaIndex (3,5,6),true,(65359/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,6),true,(65359/500000)⟩,
    ⟨areaIndex (2,6,8),true,(167127/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(153977/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(16507/100000)⟩,
    ⟨areaIndex (1,6,8),true,(110273/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(178003/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(93547/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(105329/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[259,
    226,
    240,
    261,
    244,
    25,
    8],⟨areaIndex (4,5,6),true,(135533/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[262,
    14,
    5],⟨areaIndex (0,1,8),true,(304253/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[248,
    253,
    5],⟨areaIndex (0,2,3),true,(35107/100000)⟩⟩,
    .regular ⟨.polynomial 29,[246,
    254,
    18],⟨areaIndex (0,2,4),true,(17537/62500)⟩⟩,
    .regular ⟨.polynomial 14,[255,
    244,
    6],⟨areaIndex (0,2,7),true,(339977/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[256,
    18,
    6],⟨areaIndex (0,2,8),true,(361107/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[233,
    239,
    6],⟨areaIndex (1,3,5),true,(158359/500000)⟩⟩,
    .regular ⟨.polynomial 17,[234,
    236,
    6],⟨areaIndex (1,4,5),true,(321533/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,4,5),true,(321533/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(158359/500000)⟩,
    ⟨areaIndex (0,2,8),true,(361107/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(339977/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(17537/62500)⟩,
    ⟨areaIndex (0,2,3),true,(35107/100000)⟩,
    ⟨areaIndex (0,1,8),true,(304253/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(135533/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 19,[5,
    252,
    261,
    27,
    262],⟨areaIndex (0,3,5),true,(25943/250000)⟩⟩,
    .regular ⟨.polynomial 26,[5,
    25,
    4,
    28,
    265],⟨areaIndex (0,4,7),true,(70859/500000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    233,
    5,
    30,
    266],⟨areaIndex (2,4,7),true,(37593/250000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    225,
    30,
    18,
    235],⟨areaIndex (0,3,8),true,(182343/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    226,
    31,
    19,
    257],⟨areaIndex (2,3,4),true,(97219/500000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    227,
    208,
    0,
    232],⟨areaIndex (0,3,4),true,(28229/200000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    228,
    209,
    21,
    259],⟨areaIndex (2,4,8),true,(97783/500000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    22,
    9,
    238,
    271],⟨areaIndex (2,7,8),true,(56597/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,7,8),true,(56597/500000)⟩,
    ⟨areaIndex (2,4,8),true,(97783/500000)⟩,
    ⟨areaIndex (0,3,4),true,(28229/200000)⟩,
    ⟨areaIndex (2,3,4),true,(97219/500000)⟩,
    ⟨areaIndex (0,3,8),true,(182343/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(37593/250000)⟩,
    ⟨areaIndex (0,4,7),true,(70859/500000)⟩,
    ⟨areaIndex (0,3,5),true,(25943/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 22,[13,
    227,
    4,
    239,
    237],⟨areaIndex (0,3,7),true,(2773/20000)⟩⟩,
    .regular ⟨.polynomial 28,[268,
    16,
    260,
    235,
    258],⟨areaIndex (2,4,6),true,(47297/500000)⟩⟩,
    .regular ⟨.polynomial 23,[13,
    216,
    8,
    2,
    238],⟨areaIndex (0,7,8),true,(11573/62500)⟩⟩,
    .regular ⟨.polynomial 24,[270,
    0,
    13,
    259,
    268],⟨areaIndex (0,6,8),true,(101129/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    234,
    29,
    30,
    232],⟨areaIndex (1,3,4),true,(36463/200000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    230,
    13,
    235,
    237],⟨areaIndex (1,4,8),true,(246167/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    231,
    14,
    236,
    250],⟨areaIndex (3,4,5),true,(71557/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    234,
    255,
    237,
    238],⟨areaIndex (1,3,8),true,(51321/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,3,8),true,(51321/500000)⟩,
    ⟨areaIndex (3,4,5),true,(71557/500000)⟩,
    ⟨areaIndex (1,4,8),true,(246167/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(36463/200000)⟩,
    ⟨areaIndex (0,6,8),true,(101129/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(11573/62500)⟩,
    ⟨areaIndex (2,4,6),true,(47297/500000)⟩,
    ⟨areaIndex (0,3,7),true,(2773/20000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 25,[16,
    222,
    221,
    233,
    252],⟨areaIndex (4,5,7),true,(26279/200000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    236,
    248,
    239,
    240],⟨areaIndex (2,3,8),true,(105339/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    237,
    249,
    225,
    247],⟨areaIndex (3,5,7),true,(23393/250000)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [24,
    279] ⟨areaIndex (2,3,5),true,(178037/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[290,
    257,
    271,
    289,
    26,
    6],⟨areaIndex (1,6,8),true,(13797/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[291,
    258,
    272,
    290,
    26,
    267,
    16],⟨areaIndex (2,3,6),true,(41273/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[292,
    259,
    273,
    291,
    25,
    267,
    19],⟨areaIndex (2,6,7),true,(154031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[293,
    260,
    274,
    292,
    25,
    267,
    16],⟨areaIndex (2,6,8),true,(167331/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,6,8),true,(167331/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(154031/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(41273/250000)⟩,
    ⟨areaIndex (1,6,8),true,(13797/125000)⟩,
    ⟨areaIndex (2,3,5),true,(178037/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(23393/250000)⟩,
    ⟨areaIndex (2,3,8),true,(105339/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(26279/200000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[291,
    258,
    272,
    293,
    23,
    25,
    5],⟨areaIndex (3,5,6),true,(65377/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,5,false⟩,[292,
    259,
    273,
    294,
    277,
    25,
    8],⟨areaIndex (4,5,6),true,(67767/500000)⟩⟩,
    .regular ⟨.polynomial 12,[295,
    14,
    5],⟨areaIndex (0,1,8),true,(60901/200000)⟩⟩,
    .regular ⟨.polynomial 13,[281,
    286,
    5],⟨areaIndex (0,2,3),true,(87773/250000)⟩⟩,
    .regular ⟨.polynomial 29,[279,
    287,
    18],⟨areaIndex (0,2,4),true,(140297/500000)⟩⟩,
    .regular ⟨.polynomial 14,[288,
    277,
    6],⟨areaIndex (0,2,7),true,(340031/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[289,
    18,
    6],⟨areaIndex (0,2,8),true,(18073/50000)⟩⟩,
    .regular ⟨.polynomial 16,[266,
    272,
    6],⟨areaIndex (1,3,5),true,(158377/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,3,5),true,(158377/500000)⟩,
    ⟨areaIndex (0,2,8),true,(18073/50000)⟩,
    ⟨areaIndex (0,2,7),true,(340031/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(140297/500000)⟩,
    ⟨areaIndex (0,2,3),true,(87773/250000)⟩,
    ⟨areaIndex (0,1,8),true,(60901/200000)⟩,
    ⟨areaIndex (4,5,6),true,(67767/500000)⟩,
    ⟨areaIndex (3,5,6),true,(65377/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 17,[267,
    269,
    6],⟨areaIndex (1,4,5),true,(160767/500000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    285,
    294,
    27,
    295],⟨areaIndex (0,3,5),true,(103779/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[5,
    25,
    4,
    28,
    298],⟨areaIndex (0,4,7),true,(141749/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    266,
    5,
    30,
    299],⟨areaIndex (2,4,7),true,(30083/200000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    258,
    30,
    18,
    268],⟨areaIndex (0,3,8),true,(182357/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    259,
    31,
    19,
    290],⟨areaIndex (2,3,4),true,(194453/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    260,
    241,
    0,
    265],⟨areaIndex (0,3,4),true,(35287/250000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    261,
    242,
    21,
    292],⟨areaIndex (2,4,8),true,(97869/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,8),true,(97869/500000)⟩,
    ⟨areaIndex (0,3,4),true,(35287/250000)⟩,
    ⟨areaIndex (2,3,4),true,(194453/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(182357/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(30083/200000)⟩,
    ⟨areaIndex (0,4,7),true,(141749/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103779/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(160767/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 21,[10,
    22,
    9,
    271,
    304],⟨areaIndex (2,7,8),true,(56631/500000)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    260,
    4,
    272,
    270],⟨areaIndex (0,3,7),true,(138659/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    248,
    7,
    1,
    270],⟨areaIndex (0,7,8),true,(2894/15625)⟩⟩,
    .regular ⟨.polynomial 24,[302,
    0,
    12,
    291,
    300],⟨areaIndex (0,6,8),true,(101203/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[12,
    266,
    28,
    29,
    264],⟨areaIndex (1,3,4),true,(91169/500000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    262,
    12,
    267,
    269],⟨areaIndex (1,4,8),true,(246173/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    263,
    13,
    268,
    282],⟨areaIndex (3,4,5),true,(143117/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    266,
    287,
    269,
    270],⟨areaIndex (1,3,8),true,(102647/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,3,8),true,(102647/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(143117/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(246173/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(91169/500000)⟩,
    ⟨areaIndex (0,6,8),true,(101203/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(2894/15625)⟩,
    ⟨areaIndex (0,3,7),true,(138659/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(56631/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 6,[10,
    267,
    279,
    270,
    271],⟨areaIndex (2,3,8),true,(52671/500000)⟩⟩,
    .regular ⟨.polynomial 31,[29,
    268,
    280,
    256,
    278],⟨areaIndex (3,5,7),true,(93581/1000000)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [22,
    310] ⟨areaIndex (2,3,5),true,(2782/15625)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[321,
    288,
    302,
    320,
    24,
    5],⟨areaIndex (1,6,8),true,(27607/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[322,
    289,
    303,
    321,
    24,
    298,
    14],⟨areaIndex (2,3,6),true,(1651/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[323,
    290,
    304,
    322,
    23,
    298,
    17],⟨areaIndex (2,6,7),true,(154051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[324,
    291,
    305,
    323,
    23,
    298,
    14],⟨areaIndex (2,6,8),true,(167437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[322,
    289,
    303,
    324,
    21,
    23,
    5],⟨areaIndex (3,5,6),true,(130767/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,6),true,(130767/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(167437/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(154051/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(1651/10000)⟩,
    ⟨areaIndex (1,6,8),true,(27607/250000)⟩,
    ⟨areaIndex (2,3,5),true,(2782/15625)⟩,
    ⟨areaIndex (3,5,7),true,(93581/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(52671/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 12,[325,
    12,
    4],⟨areaIndex (0,1,8),true,(304631/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[311,
    316,
    4],⟨areaIndex (0,2,3),true,(3511/10000)⟩⟩,
    .regular ⟨.polynomial 14,[317,
    306,
    4],⟨areaIndex (0,2,7),true,(340051/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[318,
    15,
    4],⟨areaIndex (0,2,8),true,(9041/25000)⟩⟩,
    .regular ⟨.polynomial 16,[295,
    301,
    4],⟨areaIndex (1,3,5),true,(316767/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[330,
    15,
    4,
    298,
    331],⟨areaIndex (1,6,8),true,(110453/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    314,
    323,
    23,
    324],⟨areaIndex (0,3,5),true,(103781/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[34,
    21,
    4,
    24,
    327],⟨areaIndex (0,4,7),true,(443/3125)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,7),true,(443/3125)⟩,
    ⟨areaIndex (0,3,5),true,(103781/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(110453/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(316767/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(9041/25000)⟩,
    ⟨areaIndex (0,2,7),true,(340051/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(3511/10000)⟩,
    ⟨areaIndex (0,1,8),true,(304631/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 1,[35,
    295,
    5,
    26,
    328],⟨areaIndex (2,4,7),true,(150429/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[7,
    287,
    26,
    16,
    297],⟨areaIndex (0,3,8),true,(91181/500000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    288,
    27,
    17,
    319],⟨areaIndex (2,3,4),true,(97229/500000)⟩⟩,
    .regular ⟨.polynomial 20,[38,
    289,
    270,
    0,
    294],⟨areaIndex (0,3,4),true,(141149/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[8,
    290,
    271,
    19,
    321],⟨areaIndex (2,4,8),true,(7833/40000)⟩⟩,
    .regular ⟨.polynomial 21,[10,
    20,
    9,
    300,
    333],⟨areaIndex (2,7,8),true,(22659/200000)⟩⟩,
    .regular ⟨.polynomial 22,[12,
    289,
    4,
    301,
    299],⟨areaIndex (0,3,7),true,(138663/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    277,
    7,
    1,
    299],⟨areaIndex (0,7,8),true,(46309/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,7,8),true,(46309/250000)⟩,
    ⟨areaIndex (0,3,7),true,(138663/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(22659/200000)⟩,
    ⟨areaIndex (2,4,8),true,(7833/40000)⟩,
    ⟨areaIndex (0,3,4),true,(141149/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(97229/500000)⟩,
    ⟨areaIndex (0,3,8),true,(91181/500000)⟩,
    ⟨areaIndex (2,4,7),true,(150429/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 24,[331,
    0,
    12,
    320,
    329],⟨areaIndex (0,6,8),true,(2531/25000)⟩⟩,
    .regular ⟨.polynomial 3,[12,
    295,
    25,
    26,
    293],⟨areaIndex (1,3,4),true,(91173/500000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    291,
    41,
    296,
    298],⟨areaIndex (1,4,8),true,(123087/500000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    292,
    42,
    297,
    311],⟨areaIndex (3,4,5),true,(71559/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    295,
    316,
    298,
    299],⟨areaIndex (1,3,8),true,(102649/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[10,
    296,
    308,
    299,
    300],⟨areaIndex (2,3,8),true,(105343/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    297,
    309,
    285,
    307],⟨areaIndex (3,5,7),true,(5849/62500)⟩⟩,
    .support 30 ⟨areaIndex (0,2,3),areaIndex (0,2,5),areaIndex (2,3,5),(1023/1000)⟩ [21,
    339] ⟨areaIndex (2,3,5),true,(44513/250000)⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,5),true,(44513/250000)⟩,
    ⟨areaIndex (3,5,7),true,(5849/62500)⟩,
    ⟨areaIndex (2,3,8),true,(105343/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(102649/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(71559/500000)⟩,
    ⟨areaIndex (1,4,8),true,(123087/500000)⟩,
    ⟨areaIndex (1,3,4),true,(91173/500000)⟩,
    ⟨areaIndex (0,6,8),true,(2531/25000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[350,
    317,
    331,
    349,
    22,
    326,
    13],⟨areaIndex (2,3,6),true,(82551/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[351,
    318,
    332,
    350,
    22,
    326,
    16],⟨areaIndex (2,6,7),true,(154057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[352,
    319,
    333,
    351,
    22,
    326,
    13],⟨areaIndex (2,6,8),true,(16749/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[350,
    317,
    331,
    352,
    20,
    22,
    4],⟨areaIndex (3,5,6),true,(32693/250000)⟩⟩,
    .regular ⟨.polynomial 12,[353,
    11,
    22],⟨areaIndex (0,1,8),true,(304693/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[339,
    344,
    4],⟨areaIndex (0,2,3),true,(175551/500000)⟩⟩,
    .regular ⟨.polynomial 14,[345,
    334,
    4],⟨areaIndex (0,2,7),true,(340057/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[346,
    14,
    4],⟨areaIndex (0,2,8),true,(36173/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,2,8),true,(36173/100000)⟩,
    ⟨areaIndex (0,2,7),true,(340057/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(175551/500000)⟩,
    ⟨areaIndex (0,1,8),true,(304693/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(32693/250000)⟩,
    ⟨areaIndex (2,6,8),true,(16749/100000)⟩,
    ⟨areaIndex (2,6,7),true,(154057/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(82551/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 16,[323,
    329,
    4],⟨areaIndex (1,3,5),true,(79193/250000)⟩⟩,
    .regular ⟨.polynomial 32,[358,
    14,
    4,
    326,
    359],⟨areaIndex (1,6,8),true,(55233/500000)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    342,
    351,
    22,
    352],⟨areaIndex (0,3,5),true,(51891/500000)⟩⟩,
    .regular ⟨.polynomial 26,[62,
    20,
    4,
    23,
    355],⟨areaIndex (0,4,7),true,(141763/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[63,
    323,
    5,
    25,
    356],⟨areaIndex (2,4,7),true,(75217/500000)⟩⟩,
    .regular ⟨.polynomial 2,[7,
    315,
    25,
    15,
    346],⟨areaIndex (2,3,4),true,(194459/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[6,
    316,
    297,
    16,
    347],⟨areaIndex (2,4,8),true,(48967/250000)⟩⟩,
    .regular ⟨.polynomial 21,[8,
    17,
    7,
    326,
    359],⟨areaIndex (2,7,8),true,(11331/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,8),true,(11331/100000)⟩,
    ⟨areaIndex (2,4,8),true,(48967/250000)⟩,
    ⟨areaIndex (2,3,4),true,(194459/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(75217/500000)⟩,
    ⟨areaIndex (0,4,7),true,(141763/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(51891/500000)⟩,
    ⟨areaIndex (1,6,8),true,(55233/500000)⟩,
    ⟨areaIndex (1,3,5),true,(79193/250000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 23,[9,
    302,
    4,
    0,
    324],⟨areaIndex (0,7,8),true,(185243/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[356,
    0,
    9,
    345,
    354],⟨areaIndex (0,6,8),true,(50629/500000)⟩⟩,
    .regular ⟨.polynomial 3,[9,
    320,
    21,
    22,
    318],⟨areaIndex (1,3,4),true,(3647/20000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    316,
    66,
    321,
    323],⟨areaIndex (1,4,8),true,(9847/40000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    317,
    67,
    322,
    336],⟨areaIndex (3,4,5),true,(143119/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[7,
    320,
    332,
    323,
    324],⟨areaIndex (2,3,8),true,(1646/15625)⟩⟩,
    .regular ⟨.polynomial 31,[22,
    321,
    333,
    309,
    331],⟨areaIndex (3,5,7),true,(18717/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[373,
    340,
    354,
    372,
    17,
    349,
    9],⟨areaIndex (2,3,6),true,(165103/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,3,6),true,(165103/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(18717/200000)⟩,
    ⟨areaIndex (2,3,8),true,(1646/15625)⟩,
    ⟨areaIndex (3,4,5),true,(143119/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(9847/40000)⟩,
    ⟨areaIndex (1,3,4),true,(3647/20000)⟩,
    ⟨areaIndex (0,6,8),true,(50629/500000)⟩,
    ⟨areaIndex (0,7,8),true,(185243/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[374,
    341,
    355,
    373,
    17,
    349,
    11],⟨areaIndex (2,6,7),true,(7703/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[375,
    342,
    356,
    374,
    17,
    349,
    10],⟨areaIndex (2,6,8),true,(167517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[373,
    340,
    354,
    375,
    15,
    17,
    3],⟨areaIndex (3,5,6),true,(130773/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[376,
    9,
    17],⟨areaIndex (0,1,8),true,(76181/250000)⟩⟩,
    .regular ⟨.polynomial 13,[362,
    367,
    4],⟨areaIndex (0,2,3),true,(351103/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[368,
    357,
    4],⟨areaIndex (0,2,7),true,(17003/50000)⟩⟩,
    .regular ⟨.polynomial 15,[369,
    12,
    4],⟨areaIndex (0,2,8),true,(14471/40000)⟩⟩,
    .regular ⟨.polynomial 16,[346,
    352,
    4],⟨areaIndex (1,3,5),true,(316773/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,3,5),true,(316773/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(14471/40000)⟩,
    ⟨areaIndex (0,2,7),true,(17003/50000)⟩,
    ⟨areaIndex (0,2,3),true,(351103/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(76181/250000)⟩,
    ⟨areaIndex (3,5,6),true,(130773/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(167517/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(7703/50000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 32,[381,
    12,
    4,
    349,
    382],⟨areaIndex (1,6,8),true,(13809/125000)⟩⟩,
    .regular ⟨.polynomial 26,[84,
    42,
    3,
    45,
    377],⟨areaIndex (0,4,7),true,(35441/250000)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    336,
    46,
    12,
    346],⟨areaIndex (0,3,8),true,(45591/250000)⟩⟩,
    .regular ⟨.polynomial 2,[6,
    337,
    47,
    13,
    368],⟨areaIndex (2,3,4),true,(9723/50000)⟩⟩,
    .regular ⟨.polynomial 27,[5,
    338,
    319,
    14,
    369],⟨areaIndex (2,4,8),true,(19589/100000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    15,
    6,
    348,
    381],⟨areaIndex (2,7,8),true,(56659/500000)⟩⟩,
    .regular ⟨.polynomial 22,[9,
    337,
    3,
    349,
    347],⟨areaIndex (0,3,7),true,(17333/125000)⟩⟩,
    .regular ⟨.polynomial 23,[9,
    325,
    5,
    1,
    347],⟨areaIndex (0,7,8),true,(92623/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,7,8),true,(92623/500000)⟩,
    ⟨areaIndex (0,3,7),true,(17333/125000)⟩,
    ⟨areaIndex (2,7,8),true,(56659/500000)⟩,
    ⟨areaIndex (2,4,8),true,(19589/100000)⟩,
    ⟨areaIndex (2,3,4),true,(9723/50000)⟩,
    ⟨areaIndex (0,3,8),true,(45591/250000)⟩,
    ⟨areaIndex (0,4,7),true,(35441/250000)⟩,
    ⟨areaIndex (1,6,8),true,(13809/125000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 24,[379,
    0,
    9,
    368,
    377],⟨areaIndex (0,6,8),true,(101267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[391,
    358,
    372,
    390,
    10,
    365,
    4],⟨areaIndex (2,6,8),true,(16753/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[389,
    356,
    370,
    391,
    31,
    10,
    19],⟨areaIndex (3,5,6),true,(65387/500000)⟩⟩,
    .regular ⟨.polynomial 12,[392,
    2,
    10],⟨areaIndex (0,1,8),true,(304739/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[383,
    3,
    2],⟨areaIndex (0,2,8),true,(361797/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[360,
    366,
    2],⟨areaIndex (1,3,5),true,(158387/500000)⟩⟩,
    .regular ⟨.polynomial 26,[97,
    7,
    16,
    58,
    390],⟨areaIndex (0,4,7),true,(28353/200000)⟩⟩,
    .regular ⟨.polynomial 1,[98,
    358,
    17,
    11,
    391],⟨areaIndex (2,4,7),true,(37609/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,4,7),true,(37609/250000)⟩,
    ⟨areaIndex (0,4,7),true,(28353/200000)⟩,
    ⟨areaIndex (1,3,5),true,(158387/500000)⟩,
    ⟨areaIndex (0,2,8),true,(361797/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(304739/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(65387/500000)⟩,
    ⟨areaIndex (2,6,8),true,(16753/100000)⟩,
    ⟨areaIndex (0,6,8),true,(101267/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 27,[3,
    350,
    331,
    26,
    381],⟨areaIndex (2,4,8),true,(195901/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[19,
    27,
    4,
    360,
    393],⟨areaIndex (2,7,8),true,(113321/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    336,
    3,
    0,
    358],⟨areaIndex (0,7,8),true,(185247/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[390,
    0,
    6,
    379,
    388],⟨areaIndex (0,6,8),true,(12659/125000)⟩⟩,
    .regular ⟨.polynomial 3,[6,
    354,
    55,
    31,
    352],⟨areaIndex (1,3,4),true,(182351/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    350,
    100,
    355,
    357],⟨areaIndex (1,4,8),true,(7693/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[404,
    371,
    385,
    403,
    10,
    0],⟨areaIndex (1,6,8),true,(27619/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[405,
    372,
    386,
    404,
    25,
    380,
    7],⟨areaIndex (2,6,7),true,(154061/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,6,7),true,(154061/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(27619/250000)⟩,
    ⟨areaIndex (1,4,8),true,(7693/31250)⟩,
    ⟨areaIndex (1,3,4),true,(182351/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(12659/125000)⟩,
    ⟨areaIndex (0,7,8),true,(185247/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(113321/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(195901/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[406,
    373,
    387,
    405,
    11,
    380,
    7],⟨areaIndex (2,6,8),true,(167537/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[406,
    5,
    2],⟨areaIndex (0,1,8),true,(76187/250000)⟩⟩,
    .regular ⟨.polynomial 14,[397,
    386,
    2],⟨areaIndex (0,2,7),true,(340061/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[398,
    7,
    2],⟨areaIndex (0,2,8),true,(361809/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[409,
    6,
    2,
    377,
    410],⟨areaIndex (1,6,8),true,(110477/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[1,
    363,
    344,
    39,
    394],⟨areaIndex (2,4,8),true,(195907/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[3,
    40,
    2,
    373,
    406],⟨areaIndex (2,7,8),true,(113323/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[4,
    349,
    16,
    0,
    371],⟨areaIndex (0,7,8),true,(5789/31250)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,7,8),true,(5789/31250)⟩,
    ⟨areaIndex (2,7,8),true,(113323/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(195907/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(110477/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(361809/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(340061/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(76187/250000)⟩,
    ⟨areaIndex (2,6,8),true,(167537/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 24,[403,
    0,
    4,
    392,
    401],⟨areaIndex (0,6,8),true,(50637/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[415,
    382,
    396,
    414,
    5,
    389,
    3],⟨areaIndex (2,6,8),true,(8377/50000)⟩⟩,
    .regular ⟨.polynomial 12,[415,
    1,
    5],⟨areaIndex (0,1,8),true,(304751/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[406,
    2,
    1],⟨areaIndex (0,2,8),true,(180907/500000)⟩⟩,
    .regular ⟨.polynomial 32,[417,
    14,
    1,
    385,
    418],⟨areaIndex (1,6,8),true,(55239/500000)⟩⟩,
    .regular ⟨.polynomial 27,[1,
    371,
    352,
    47,
    402],⟨areaIndex (2,4,8),true,(195909/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[11,
    48,
    2,
    381,
    414],⟨areaIndex (2,7,8),true,(28331/250000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    357,
    24,
    0,
    379],⟨areaIndex (0,7,8),true,(185249/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,7,8),true,(185249/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(28331/250000)⟩,
    ⟨areaIndex (2,4,8),true,(195909/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(55239/500000)⟩,
    ⟨areaIndex (0,2,8),true,(180907/500000)⟩,
    ⟨areaIndex (0,1,8),true,(304751/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(8377/50000)⟩,
    ⟨areaIndex (0,6,8),true,(50637/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 24,[411,
    0,
    4,
    400,
    409],⟨areaIndex (0,6,8),true,(4051/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[423,
    390,
    404,
    422,
    5,
    397,
    3],⟨areaIndex (2,6,8),true,(83771/500000)⟩⟩,
    .regular ⟨.polynomial 15,[413,
    1,
    0],⟨areaIndex (0,2,8),true,(361817/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[0,
    377,
    358,
    53,
    408],⟨areaIndex (2,4,8),true,(19591/100000)⟩⟩,
    .regular ⟨.polynomial 24,[415,
    4,
    1,
    404,
    413],⟨areaIndex (0,6,8),true,(25319/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[427,
    394,
    408,
    426,
    2,
    401,
    1],⟨areaIndex (2,6,8),true,(167543/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[427,
    1,
    9],⟨areaIndex (0,1,8),true,(152377/500000)⟩⟩,
    .regular ⟨.polynomial 15,[418,
    2,
    1],⟨areaIndex (0,2,8),true,(361819/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,8),true,(361819/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(152377/500000)⟩,
    ⟨areaIndex (2,6,8),true,(167543/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(25319/250000)⟩,
    ⟨areaIndex (2,4,8),true,(19591/100000)⟩,
    ⟨areaIndex (0,2,8),true,(361817/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(83771/500000)⟩,
    ⟨areaIndex (0,6,8),true,(4051/40000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 32,[429,
    26,
    1,
    397,
    430],⟨areaIndex (1,6,8),true,(110479/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[430,
    4,
    0],⟨areaIndex (0,1,8),true,(60951/200000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,8),true,(60951/200000)⟩,
    ⟨areaIndex (1,6,8),true,(110479/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def bounds : List Endpoint := state47

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage98Coordinates.final_holds S ht hg
  have hs := Context35.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed56 S ht hg hbox hs,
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
      clause22_holds S hs,
      clause23_holds S hs,
      clause24_holds S hs,
      clause25_holds S hs,
      clause26_holds S hs,
      clause27_holds S hs,
      clause28_holds S hs,
      clause29_holds S hs,
      clause30_holds S hs,
      clause31_holds S hs,
      clause32_holds S hs,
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
  have h21 := replayFast_sound hs S.domain.area_vars hc h20 checked20
  have h22 := replayFast_sound hs S.domain.area_vars hc h21 checked21
  have h23 := replayFast_sound hs S.domain.area_vars hc h22 checked22
  have h24 := replayFast_sound hs S.domain.area_vars hc h23 checked23
  have h25 := replayFast_sound hs S.domain.area_vars hc h24 checked24
  have h26 := replayFast_sound hs S.domain.area_vars hc h25 checked25
  have h27 := replayFast_sound hs S.domain.area_vars hc h26 checked26
  have h28 := replayFast_sound hs S.domain.area_vars hc h27 checked27
  have h29 := replayFast_sound hs S.domain.area_vars hc h28 checked28
  have h30 := replayFast_sound hs S.domain.area_vars hc h29 checked29
  have h31 := replayFast_sound hs S.domain.area_vars hc h30 checked30
  have h32 := replayFast_sound hs S.domain.area_vars hc h31 checked31
  have h33 := replayFast_sound hs S.domain.area_vars hc h32 checked32
  have h34 := replayFast_sound hs S.domain.area_vars hc h33 checked33
  have h35 := replayFast_sound hs S.domain.area_vars hc h34 checked34
  have h36 := replayFast_sound hs S.domain.area_vars hc h35 checked35
  have h37 := replayFast_sound hs S.domain.area_vars hc h36 checked36
  have h38 := replayFast_sound hs S.domain.area_vars hc h37 checked37
  have h39 := replayFast_sound hs S.domain.area_vars hc h38 checked38
  have h40 := replayFast_sound hs S.domain.area_vars hc h39 checked39
  have h41 := replayFast_sound hs S.domain.area_vars hc h40 checked40
  have h42 := replayFast_sound hs S.domain.area_vars hc h41 checked41
  have h43 := replayFast_sound hs S.domain.area_vars hc h42 checked42
  have h44 := replayFast_sound hs S.domain.area_vars hc h43 checked43
  have h45 := replayFast_sound hs S.domain.area_vars hc h44 checked44
  have h46 := replayFast_sound hs S.domain.area_vars hc h45 checked45
  have h47 := replayFast_sound hs S.domain.area_vars hc h46 checked46
  have h48 := replayFast_sound hs S.domain.area_vars hc h47 checked47
  exact h48

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (3,7,8),false,(18594564013/100000000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (4,5,8),false,(132205747/500000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound265 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (1,4,7),true,(76259/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound273 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,4,8),true,(60381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound904 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (4,5,6),true,(67767/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound929 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,2,4),true,(140297/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound935 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (1,4,5),true,(160767/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1013 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,3,4),true,(141149/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1086 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (3,4,5),true,(143119/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1088 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (2,3,8),true,(1646/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1095 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (2,3,6),true,(165103/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,2,3),true,(351103/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1136 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,3,8),true,(45591/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1137 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (2,3,4),true,(9723/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,3,7),true,(17333/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1171 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (1,3,5),true,(158387/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,2,7),true,(340061/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (2,6,8),true,(167543/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1259 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,2,8),true,(361819/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1267 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context35.given) :
    (⟨areaIndex (0,1,8),true,(60951/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Areas
