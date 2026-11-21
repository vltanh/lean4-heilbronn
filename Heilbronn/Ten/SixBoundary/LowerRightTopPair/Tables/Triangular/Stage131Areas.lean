module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage130Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage131Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 131 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage131Areas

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
local notation "facts" => Context49.facts

theorem previous130 (hg : AllHold (SFact.Holds W) Context49.given) :
    AllHold (SFact.Holds W) Context48.given := by
  have hn : Context48.given.all (Context49.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound10 S ht (previous130 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(61267/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound18 S ht (previous130 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound20 S ht (previous130 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(31007/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound36 S ht (previous130 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(86467/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound38 S ht (previous130 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(93141/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound58 S ht (previous130 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(783/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound64 S ht (previous130 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(38401/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,9) true false [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12])] (38401/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound76 S ht (previous130 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(6515334201/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,9) true false [((1),[2,13]),
    ((-1),[1,13])] (6515334201/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(340057/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound92 S ht (previous130 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(64973/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound118 S ht (previous130 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(35299/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound166 S ht (previous130 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(12407/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound180 S ht (previous130 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(96231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound184 S ht (previous130 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound191 S ht (previous130 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124281/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound200 S ht (previous130 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound206 S ht (previous130 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound211 S ht (previous130 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound215 S ht (previous130 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound223 S ht (previous130 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given)
    (hbox : Box.Holds Stage131Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(63373/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage130Areas.bound224 S ht (previous130 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(63373/500000)⟩,
    ⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,6,7),true,(124281/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(96231/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(12407/100000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (3,4,7),true,(35299/250000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(64973/200000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(340057/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,9),false,(6515334201/10000000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(115201/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(38401/50000)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,6,9),true,(783/8000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(93141/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,8),true,(86467/500000)⟩,
    ⟨areaIndex (0,3,7),true,(31007/100000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(61267/200000)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,2,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,3,9) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,2,4,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,2,5,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,4,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,5,6,7)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,2,6,9)
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,3,6,8)
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (1,3,6,9)
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,6,7,8)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,3,6,7)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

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
    clause13]

def steps0 : List Step := [.regular ⟨.polynomial 0,[38,
    22,
    29],⟨areaIndex (1,2,9),true,(301201/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[36,
    15,
    30],⟨areaIndex (1,3,9),true,(282231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[42,
    2,
    44,
    46,
    64,
    39,
    1],⟨areaIndex (1,2,6),true,(118211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[42,
    28,
    36,
    0,
    37,
    29,
    21],⟨areaIndex (3,6,8),true,(154827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[43,
    29,
    37,
    1,
    32,
    25,
    11],⟨areaIndex (6,7,8),true,(17411/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[41,
    27,
    34,
    2,
    66,
    63,
    52],⟨areaIndex (0,4,6),true,(123451/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[42,
    28,
    35,
    3,
    66,
    62,
    51],⟨areaIndex (0,5,6),true,(30867/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[39,
    15,
    38,
    40,
    5,
    23,
    19],⟨areaIndex (3,6,9),true,(4773/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,9),true,(4773/40000)⟩,
    ⟨areaIndex (0,5,6),true,(30867/250000)⟩,
    ⟨areaIndex (0,4,6),true,(123451/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(17411/125000)⟩,
    ⟨areaIndex (3,6,8),true,(154827/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(118211/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(282231/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(301201/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[25,
    13,
    19,
    24,
    61,
    2,
    51],⟨areaIndex (0,6,9),true,(98431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[26,
    14,
    20,
    25,
    24,
    17,
    4],⟨areaIndex (6,7,9),true,(63411/500000)⟩⟩,
    .regular ⟨.polynomial 2,[4,
    64,
    35],⟨areaIndex (0,2,4),true,(309451/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    65,
    34],⟨areaIndex (0,2,5),true,(77367/250000)⟩⟩,
    .regular ⟨.polynomial 4,[6,
    56,
    20],⟨areaIndex (0,4,7),true,(85183/250000)⟩⟩,
    .regular ⟨.polynomial 5,[6,
    57,
    16],⟨areaIndex (0,5,7),true,(77367/250000)⟩⟩,
    .regular ⟨.polynomial 6,[11,
    43,
    36],⟨areaIndex (1,2,9),true,(304211/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[50,
    45,
    11],⟨areaIndex (1,3,8),true,(340827/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,3,8),true,(340827/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(304211/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(77367/250000)⟩,
    ⟨areaIndex (0,4,7),true,(85183/250000)⟩,
    ⟨areaIndex (0,2,5),true,(77367/250000)⟩,
    ⟨areaIndex (0,2,4),true,(309451/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(63411/500000)⟩,
    ⟨areaIndex (0,6,9),true,(98431/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 8,[51,
    45,
    8],⟨areaIndex (1,3,9),true,(12213/40000)⟩⟩,
    .regular ⟨.polynomial 9,[48,
    47,
    12],⟨areaIndex (1,7,8),true,(40661/125000)⟩⟩,
    .regular ⟨.polynomial 10,[5,
    36,
    66,
    38,
    24],⟨areaIndex (0,3,4),true,(34717/250000)⟩⟩,
    .regular ⟨.polynomial 11,[71,
    65,
    70,
    5,
    60],⟨areaIndex (0,3,5),true,(94429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[75,
    43,
    13,
    74,
    7,
    44,
    29],⟨areaIndex (4,6,7),true,(3117/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[61,
    11,
    12,
    65,
    83,
    58,
    6],⟨areaIndex (1,2,6),true,(4743/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[61,
    47,
    55,
    0,
    6,
    48,
    40],⟨areaIndex (3,6,8),true,(155019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[62,
    48,
    56,
    1,
    5,
    44,
    30],⟨areaIndex (6,7,8),true,(69697/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(69697/500000)⟩,
    ⟨areaIndex (3,6,8),true,(155019/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(4743/40000)⟩,
    ⟨areaIndex (4,6,7),true,(3117/25000)⟩,
    ⟨areaIndex (0,3,5),true,(94429/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(34717/250000)⟩,
    ⟨areaIndex (1,7,8),true,(40661/125000)⟩,
    ⟨areaIndex (1,3,9),true,(12213/40000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[60,
    46,
    53,
    2,
    85,
    13,
    71],⟨areaIndex (0,4,6),true,(15487/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[61,
    47,
    54,
    3,
    85,
    13,
    70],⟨areaIndex (0,5,6),true,(30981/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[58,
    5,
    57,
    59,
    9,
    42,
    38],⟨areaIndex (3,6,9),true,(15329/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[44,
    32,
    38,
    43,
    7,
    76,
    73],⟨areaIndex (0,5,9),true,(46627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[45,
    33,
    39,
    44,
    81,
    3,
    71],⟨areaIndex (0,6,9),true,(98511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[46,
    34,
    40,
    45,
    44,
    8,
    5],⟨areaIndex (6,7,9),true,(1983/15625)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    84,
    55],⟨areaIndex (0,2,4),true,(38737/125000)⟩⟩,
    .regular ⟨.polynomial 3,[5,
    85,
    54],⟨areaIndex (0,2,5),true,(77481/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,5),true,(77481/250000)⟩,
    ⟨areaIndex (0,2,4),true,(38737/125000)⟩,
    ⟨areaIndex (6,7,9),true,(1983/15625)⟩,
    ⟨areaIndex (0,6,9),true,(98511/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(46627/500000)⟩,
    ⟨areaIndex (3,6,9),true,(15329/125000)⟩,
    ⟨areaIndex (0,5,6),true,(30981/250000)⟩,
    ⟨areaIndex (0,4,6),true,(15487/125000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 4,[7,
    76,
    11],⟨areaIndex (0,4,7),true,(42697/125000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    77,
    36],⟨areaIndex (0,5,7),true,(77481/250000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    63,
    56],⟨areaIndex (1,2,9),true,(12183/40000)⟩⟩,
    .regular ⟨.polynomial 7,[70,
    65,
    12],⟨areaIndex (1,3,8),true,(341019/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[71,
    65,
    9],⟨areaIndex (1,3,9),true,(38579/125000)⟩⟩,
    .regular ⟨.polynomial 9,[68,
    67,
    13],⟨areaIndex (1,7,8),true,(162697/500000)⟩⟩,
    .regular ⟨.polynomial 12,[19,
    51,
    90,
    56,
    57],⟨areaIndex (0,3,8),true,(34623/200000)⟩⟩,
    .regular ⟨.polynomial 12,[20,
    52,
    91,
    57,
    89],⟨areaIndex (3,4,7),true,(4417/31250)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,7),true,(4417/31250)⟩,
    ⟨areaIndex (0,3,8),true,(34623/200000)⟩,
    ⟨areaIndex (1,7,8),true,(162697/500000)⟩,
    ⟨areaIndex (1,3,9),true,(38579/125000)⟩,
    ⟨areaIndex (1,3,8),true,(341019/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(12183/40000)⟩,
    ⟨areaIndex (0,5,7),true,(77481/250000)⟩,
    ⟨areaIndex (0,4,7),true,(42697/125000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 10,[7,
    58,
    88,
    0,
    46],⟨areaIndex (0,3,4),true,(34797/250000)⟩⟩,
    .regular ⟨.polynomial 11,[93,
    87,
    2,
    7,
    82],⟨areaIndex (0,3,5),true,(11823/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[99,
    67,
    17,
    96,
    94,
    69,
    2],⟨areaIndex (3,6,7),true,(15511/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[98,
    66,
    17,
    97,
    10,
    67,
    52],⟨areaIndex (4,6,7),true,(31197/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[84,
    14,
    15,
    88,
    106,
    81,
    9],⟨areaIndex (1,2,6),true,(118619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[84,
    70,
    78,
    0,
    9,
    71,
    63],⟨areaIndex (3,6,8),true,(31011/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[85,
    71,
    79,
    1,
    8,
    67,
    53],⟨areaIndex (6,7,8),true,(139413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[83,
    69,
    76,
    2,
    108,
    16,
    94],⟨areaIndex (0,4,6),true,(123959/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,6),true,(123959/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(139413/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31011/200000)⟩,
    ⟨areaIndex (1,2,6),true,(118619/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(31197/250000)⟩,
    ⟨areaIndex (3,6,7),true,(15511/125000)⟩,
    ⟨areaIndex (0,3,5),true,(11823/125000)⟩,
    ⟨areaIndex (0,3,4),true,(34797/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[84,
    70,
    77,
    3,
    108,
    16,
    20],⟨areaIndex (0,5,6),true,(12401/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[81,
    5,
    80,
    82,
    12,
    65,
    61],⟨areaIndex (3,6,9),true,(1539/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[67,
    55,
    61,
    66,
    8,
    99,
    96],⟨areaIndex (0,5,9),true,(46641/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[68,
    56,
    62,
    67,
    104,
    3,
    94],⟨areaIndex (0,6,9),true,(49261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[69,
    57,
    63,
    68,
    9,
    8,
    5],⟨areaIndex (6,7,9),true,(63473/500000)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    107,
    78],⟨areaIndex (0,2,4),true,(309959/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[5,
    108,
    77],⟨areaIndex (0,2,5),true,(31001/100000)⟩⟩,
    .regular ⟨.polynomial 13,[108,
    99,
    12],⟨areaIndex (0,3,7),true,(38761/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,7),true,(38761/125000)⟩,
    ⟨areaIndex (0,2,5),true,(31001/100000)⟩,
    ⟨areaIndex (0,2,4),true,(309959/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(63473/500000)⟩,
    ⟨areaIndex (0,6,9),true,(49261/500000)⟩,
    ⟨areaIndex (0,5,9),true,(46641/500000)⟩,
    ⟨areaIndex (3,6,9),true,(1539/12500)⟩,
    ⟨areaIndex (0,5,6),true,(12401/100000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 4,[8,
    100,
    12],⟨areaIndex (0,4,7),true,(341747/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[8,
    101,
    60],⟨areaIndex (0,5,7),true,(31001/100000)⟩⟩,
    .regular ⟨.polynomial 6,[13,
    87,
    80],⟨areaIndex (1,2,9),true,(304619/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[94,
    89,
    13],⟨areaIndex (1,3,8),true,(68211/200000)⟩⟩,
    .regular ⟨.polynomial 8,[95,
    89,
    10],⟨areaIndex (1,3,9),true,(966/3125)⟩⟩,
    .regular ⟨.polynomial 9,[92,
    91,
    14],⟨areaIndex (1,7,8),true,(325413/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[21,
    75,
    6,
    80,
    81],⟨areaIndex (0,3,8),true,(21647/125000)⟩⟩,
    .regular ⟨.polynomial 12,[22,
    76,
    7,
    81,
    113],⟨areaIndex (3,4,7),true,(141393/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7),true,(141393/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(21647/125000)⟩,
    ⟨areaIndex (1,7,8),true,(325413/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(966/3125)⟩,
    ⟨areaIndex (1,3,8),true,(68211/200000)⟩,
    ⟨areaIndex (1,2,9),true,(304619/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(31001/100000)⟩,
    ⟨areaIndex (0,4,7),true,(341747/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 10,[7,
    82,
    112,
    0,
    70],⟨areaIndex (0,3,4),true,(27851/200000)⟩⟩,
    .regular ⟨.polynomial 11,[9,
    111,
    2,
    7,
    106],⟨areaIndex (0,3,5),true,(757/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[123,
    91,
    18,
    120,
    10,
    93,
    2],⟨areaIndex (3,6,7),true,(1939/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[122,
    90,
    18,
    121,
    10,
    91,
    76],⟨areaIndex (4,6,7),true,(124809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[108,
    15,
    16,
    112,
    130,
    105,
    9],⟨areaIndex (1,2,6),true,(949/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[108,
    94,
    102,
    0,
    9,
    95,
    87],⟨areaIndex (3,6,8),true,(155061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[109,
    95,
    103,
    1,
    8,
    91,
    77],⟨areaIndex (6,7,8),true,(139417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[107,
    93,
    100,
    2,
    132,
    17,
    118],⟨areaIndex (0,4,6),true,(1937/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,6),true,(1937/15625)⟩,
    ⟨areaIndex (6,7,8),true,(139417/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(155061/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(949/8000)⟩,
    ⟨areaIndex (4,6,7),true,(124809/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(1939/15625)⟩,
    ⟨areaIndex (0,3,5),true,(757/8000)⟩,
    ⟨areaIndex (0,3,4),true,(27851/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[108,
    94,
    101,
    3,
    132,
    17,
    21],⟨areaIndex (0,5,6),true,(124027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[105,
    5,
    104,
    106,
    12,
    89,
    85],⟨areaIndex (3,6,9),true,(123193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[91,
    79,
    85,
    90,
    8,
    123,
    120],⟨areaIndex (0,5,9),true,(93289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[92,
    80,
    86,
    91,
    128,
    3,
    118],⟨areaIndex (0,6,9),true,(24631/250000)⟩⟩,
    .regular ⟨.polynomial 2,[4,
    130,
    101],⟨areaIndex (0,2,4),true,(19373/62500)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    131,
    100],⟨areaIndex (0,2,5),true,(310027/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[131,
    122,
    11],⟨areaIndex (0,3,7),true,(19381/62500)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    123,
    11],⟨areaIndex (0,4,7),true,(341777/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,7),true,(341777/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(19381/62500)⟩,
    ⟨areaIndex (0,2,5),true,(310027/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(19373/62500)⟩,
    ⟨areaIndex (0,6,9),true,(24631/250000)⟩,
    ⟨areaIndex (0,5,9),true,(93289/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(123193/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(124027/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 5,[7,
    124,
    83],⟨areaIndex (0,5,7),true,(310027/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[116,
    111,
    11],⟨areaIndex (1,3,8),true,(341061/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[117,
    111,
    8],⟨areaIndex (1,3,9),true,(309193/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[114,
    113,
    12],⟨areaIndex (1,7,8),true,(325417/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[19,
    97,
    5,
    102,
    103],⟨areaIndex (0,3,8),true,(17319/100000)⟩⟩,
    .regular ⟨.polynomial 12,[20,
    98,
    6,
    103,
    135],⟨areaIndex (3,4,7),true,(28281/200000)⟩⟩,
    .regular ⟨.polynomial 10,[6,
    104,
    134,
    0,
    92],⟨areaIndex (0,3,4),true,(139267/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[8,
    133,
    2,
    6,
    128],⟨areaIndex (0,3,5),true,(47317/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,5),true,(47317/500000)⟩,
    ⟨areaIndex (0,3,4),true,(139267/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(28281/200000)⟩,
    ⟨areaIndex (0,3,8),true,(17319/100000)⟩,
    ⟨areaIndex (1,7,8),true,(325417/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(309193/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(341061/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(310027/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[145,
    113,
    16,
    142,
    9,
    115,
    2],⟨areaIndex (3,6,7),true,(62049/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[144,
    112,
    16,
    143,
    9,
    113,
    98],⟨areaIndex (4,6,7),true,(124813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[129,
    115,
    123,
    21,
    8,
    116,
    108],⟨areaIndex (3,6,8),true,(77531/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[127,
    113,
    120,
    22,
    152,
    14,
    138],⟨areaIndex (0,4,6),true,(12397/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[128,
    114,
    121,
    23,
    152,
    14,
    17],⟨areaIndex (0,5,6),true,(124031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[125,
    3,
    124,
    126,
    10,
    109,
    105],⟨areaIndex (3,6,9),true,(30801/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[111,
    99,
    105,
    110,
    6,
    143,
    140],⟨areaIndex (0,5,9),true,(93291/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[3,
    149,
    120],⟨areaIndex (0,2,4),true,(30997/100000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,4),true,(30997/100000)⟩,
    ⟨areaIndex (0,5,9),true,(93291/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(30801/250000)⟩,
    ⟨areaIndex (0,5,6),true,(124031/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(12397/100000)⟩,
    ⟨areaIndex (3,6,8),true,(77531/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124813/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(62049/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 3,[3,
    150,
    119],⟨areaIndex (0,2,5),true,(310031/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[150,
    141,
    8],⟨areaIndex (0,3,7),true,(155049/500000)⟩⟩,
    .regular ⟨.polynomial 4,[6,
    142,
    8],⟨areaIndex (0,4,7),true,(341783/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[134,
    129,
    8],⟨areaIndex (1,3,8),true,(170531/500000)⟩⟩,
    .regular ⟨.polynomial 8,[135,
    129,
    6],⟨areaIndex (1,3,9),true,(77301/250000)⟩⟩,
    .regular ⟨.polynomial 12,[14,
    114,
    3,
    119,
    151],⟨areaIndex (3,4,7),true,(4419/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[157,
    125,
    9,
    156,
    3,
    126,
    111],⟨areaIndex (4,6,7),true,(62407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[139,
    125,
    132,
    34,
    163,
    6,
    8],⟨areaIndex (0,5,6),true,(1938/15625)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6),true,(1938/15625)⟩,
    ⟨areaIndex (4,6,7),true,(62407/500000)⟩,
    ⟨areaIndex (3,4,7),true,(4419/31250)⟩,
    ⟨areaIndex (1,3,9),true,(77301/250000)⟩,
    ⟨areaIndex (1,3,8),true,(170531/500000)⟩,
    ⟨areaIndex (0,4,7),true,(341783/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(155049/500000)⟩,
    ⟨areaIndex (0,2,5),true,(310031/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[136,
    1,
    135,
    137,
    3,
    120,
    116],⟨areaIndex (3,6,9),true,(61603/500000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    159,
    128],⟨areaIndex (0,2,5),true,(19377/62500)⟩⟩,
    .regular ⟨.polynomial 4,[14,
    150,
    3],⟨areaIndex (0,4,7),true,(42723/125000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    151,
    110],⟨areaIndex (0,5,7),true,(19377/62500)⟩⟩,
    .regular ⟨.polynomial 8,[143,
    137,
    3],⟨areaIndex (1,3,9),true,(154603/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,9),true,(154603/500000)⟩,
    ⟨areaIndex (0,5,7),true,(19377/62500)⟩,
    ⟨areaIndex (0,4,7),true,(42723/125000)⟩,
    ⟨areaIndex (0,2,5),true,(19377/62500)⟩,
    ⟨areaIndex (3,6,9),true,(61603/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def bounds : List Endpoint := state13

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage131Coordinates.final_holds S ht hg
  have hs := Context49.facts_hold S ht hg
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
      clause13_holds S hs,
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
  exact h14

theorem bound10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound193 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound225 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound369 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (1,2,6),true,(949/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound379 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,6,9),true,(24631/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound399 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (1,7,8),true,(325417/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound414 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (3,6,7),true,(62049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound422 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,4,6),true,(12397/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound428 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,2,4),true,(30997/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound430 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,3,7),true,(155049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound435 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (1,3,8),true,(170531/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound441 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (3,4,7),true,(4419/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound446 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (4,6,7),true,(62407/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound450 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,2,5),true,(19377/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound451 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,4,7),true,(42723/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound452 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (0,5,7),true,(19377/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context49.given) :
    (⟨areaIndex (1,3,9),true,(154603/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage131Areas
