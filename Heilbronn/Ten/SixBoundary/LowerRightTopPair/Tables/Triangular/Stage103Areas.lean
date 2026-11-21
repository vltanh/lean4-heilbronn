module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage102Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage103Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 103 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage103Areas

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
local notation "facts" => Context38.facts

theorem previous102 (hg : AllHold (SFact.Holds W) Context38.given) :
    AllHold (SFact.Holds W) Context37.given := by
  have hn : Context37.given.all (Context38.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(2714253803/4000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (2714253803/4000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound20 S ht (previous102 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(154809/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound24 S ht (previous102 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(112579/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound30 S ht (previous102 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound52 S ht (previous102 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(315491/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound84 S ht (previous102 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(19501/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound86 S ht (previous102 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(306643/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound100 S ht (previous102 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(25109/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound120 S ht (previous102 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(2351/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound180 S ht (previous102 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound204 S ht (previous102 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(26667/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound220 S ht (previous102 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),true,(26667/250000)⟩,
    ⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(2351/20000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(25109/200000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),true,(306643/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(19501/62500)⟩,
    ⟨areaIndex (1,3,4),true,(315491/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(112579/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(154809/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),false,(2714253803/4000000000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,3,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,7,8) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,2,4,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,6,8)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,6,7,8)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,4,6,7)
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[17,
    3,
    12],⟨areaIndex (1,3,8),true,(6071/20000)⟩⟩,
    .regular ⟨.polynomial 1,[14,
    1,
    13],⟨areaIndex (1,7,8),true,(73167/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[25,
    10,
    18,
    23,
    1,
    11,
    6],⟨areaIndex (3,6,8),true,(143711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[26,
    11,
    19,
    24,
    1,
    8,
    4],⟨areaIndex (6,7,8),true,(131623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[24,
    10,
    16,
    25,
    36,
    34,
    29],⟨areaIndex (0,4,6),true,(23357/200000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    33,
    13],⟨areaIndex (0,2,4),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 3,[23,
    18,
    3],⟨areaIndex (1,3,8),true,(329711/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[20,
    19,
    3],⟨areaIndex (1,7,8),true,(317623/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,7,8),true,(317623/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(329711/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(60557/200000)⟩,
    ⟨areaIndex (0,4,6),true,(23357/200000)⟩,
    ⟨areaIndex (6,7,8),true,(131623/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(143711/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(73167/250000)⟩,
    ⟨areaIndex (1,3,8),true,(6071/20000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 5,[2,
    18,
    35,
    19,
    39],⟨areaIndex (2,4,7),true,(49391/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[32,
    17,
    25,
    30,
    2,
    18,
    13],⟨areaIndex (3,6,8),true,(9191/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[33,
    18,
    26,
    31,
    2,
    15,
    11],⟨areaIndex (6,7,8),true,(67407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[33,
    18,
    25,
    32,
    26,
    2,
    13],⟨areaIndex (4,6,7),true,(6053/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[32,
    18,
    24,
    33,
    44,
    6,
    37],⟨areaIndex (0,4,6),true,(119827/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    41,
    21],⟨areaIndex (0,2,4),true,(305827/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[31,
    26,
    4],⟨areaIndex (1,3,8),true,(5204/15625)⟩⟩,
    .regular ⟨.polynomial 6,[31,
    28,
    3],⟨areaIndex (1,4,7),true,(15353/50000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,4,7),true,(15353/50000)⟩,
    ⟨areaIndex (1,3,8),true,(5204/15625)⟩,
    ⟨areaIndex (0,2,4),true,(305827/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(119827/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(6053/50000)⟩,
    ⟨areaIndex (6,7,8),true,(67407/500000)⟩,
    ⟨areaIndex (3,6,8),true,(9191/62500)⟩,
    ⟨areaIndex (2,4,7),true,(49391/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 4,[29,
    28,
    5],⟨areaIndex (1,7,8),true,(160407/500000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    27,
    44,
    28,
    48],⟨areaIndex (2,4,7),true,(99199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[41,
    26,
    34,
    39,
    3,
    27,
    22],⟨areaIndex (3,6,8),true,(36871/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[42,
    27,
    35,
    40,
    2,
    24,
    20],⟨areaIndex (6,7,8),true,(67611/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[42,
    27,
    34,
    41,
    4,
    2,
    22],⟨areaIndex (4,6,7),true,(60583/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[41,
    27,
    33,
    42,
    53,
    7,
    46],⟨areaIndex (0,4,6),true,(15027/125000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    50,
    30],⟨areaIndex (0,2,4),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 3,[40,
    35,
    4],⟨areaIndex (1,3,8),true,(83371/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,8),true,(83371/250000)⟩,
    ⟨areaIndex (0,2,4),true,(38277/125000)⟩,
    ⟨areaIndex (0,4,6),true,(15027/125000)⟩,
    ⟨areaIndex (4,6,7),true,(60583/500000)⟩,
    ⟨areaIndex (6,7,8),true,(67611/500000)⟩,
    ⟨areaIndex (3,6,8),true,(36871/250000)⟩,
    ⟨areaIndex (2,4,7),true,(99199/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(160407/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 6,[40,
    37,
    3],⟨areaIndex (1,4,7),true,(153583/500000)⟩⟩,
    .regular ⟨.polynomial 4,[38,
    37,
    5],⟨areaIndex (1,7,8),true,(160611/500000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    36,
    53,
    37,
    57],⟨areaIndex (2,4,7),true,(24813/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[50,
    35,
    43,
    48,
    3,
    36,
    31],⟨areaIndex (3,6,8),true,(147539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[51,
    36,
    44,
    49,
    2,
    33,
    29],⟨areaIndex (6,7,8),true,(67637/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[51,
    36,
    43,
    50,
    4,
    2,
    31],⟨areaIndex (4,6,7),true,(121187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[50,
    36,
    42,
    51,
    62,
    7,
    55],⟨areaIndex (0,4,6),true,(60133/500000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    59,
    39],⟨areaIndex (0,2,4),true,(153133/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4),true,(153133/500000)⟩,
    ⟨areaIndex (0,4,6),true,(60133/500000)⟩,
    ⟨areaIndex (4,6,7),true,(121187/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(67637/500000)⟩,
    ⟨areaIndex (3,6,8),true,(147539/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(24813/250000)⟩,
    ⟨areaIndex (1,7,8),true,(160611/500000)⟩,
    ⟨areaIndex (1,4,7),true,(153583/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 3,[49,
    44,
    4],⟨areaIndex (1,3,8),true,(333539/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[49,
    46,
    3],⟨areaIndex (1,4,7),true,(307187/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[47,
    46,
    5],⟨areaIndex (1,7,8),true,(160637/500000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    45,
    62,
    46,
    66],⟨areaIndex (2,4,7),true,(99259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[59,
    44,
    52,
    57,
    3,
    45,
    40],⟨areaIndex (3,6,8),true,(73773/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[60,
    45,
    53,
    58,
    2,
    42,
    38],⟨areaIndex (6,7,8),true,(135281/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[60,
    45,
    52,
    59,
    4,
    2,
    40],⟨areaIndex (4,6,7),true,(12119/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[59,
    45,
    51,
    60,
    71,
    7,
    64],⟨areaIndex (0,4,6),true,(7517/62500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,6),true,(7517/62500)⟩,
    ⟨areaIndex (4,6,7),true,(12119/100000)⟩,
    ⟨areaIndex (6,7,8),true,(135281/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(73773/500000)⟩,
    ⟨areaIndex (2,4,7),true,(99259/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(160637/500000)⟩,
    ⟨areaIndex (1,4,7),true,(307187/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(333539/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 2,[0,
    68,
    48],⟨areaIndex (0,2,4),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 3,[58,
    53,
    4],⟨areaIndex (1,3,8),true,(166773/500000)⟩⟩,
    .regular ⟨.polynomial 6,[58,
    55,
    3],⟨areaIndex (1,4,7),true,(30719/100000)⟩⟩,
    .regular ⟨.polynomial 4,[56,
    55,
    5],⟨areaIndex (1,7,8),true,(321281/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    54,
    71,
    55,
    75],⟨areaIndex (2,4,7),true,(4963/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[68,
    53,
    61,
    66,
    3,
    54,
    49],⟨areaIndex (3,6,8),true,(147547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[69,
    54,
    62,
    67,
    2,
    51,
    47],⟨areaIndex (6,7,8),true,(67641/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[69,
    54,
    61,
    68,
    4,
    2,
    49],⟨areaIndex (4,6,7),true,(121191/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,7),true,(121191/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(67641/500000)⟩,
    ⟨areaIndex (3,6,8),true,(147547/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(4963/50000)⟩,
    ⟨areaIndex (1,7,8),true,(321281/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(30719/100000)⟩,
    ⟨areaIndex (1,3,8),true,(166773/500000)⟩,
    ⟨areaIndex (0,2,4),true,(9571/31250)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[68,
    54,
    60,
    69,
    80,
    7,
    73],⟨areaIndex (0,4,6),true,(120273/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    77,
    57],⟨areaIndex (0,2,4),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[67,
    62,
    4],⟨areaIndex (1,3,8),true,(333547/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[67,
    64,
    3],⟨areaIndex (1,4,7),true,(307191/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    64,
    5],⟨areaIndex (1,7,8),true,(160641/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,8),true,(160641/500000)⟩,
    ⟨areaIndex (1,4,7),true,(307191/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(333547/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(120273/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def bounds : List Endpoint := state6

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage103Coordinates.final_holds S ht hg
  have hs := Context38.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed32 S ht hg hbox hs,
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
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  exact h7

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (0,2,7),true,(154809/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (0,3,4),true,(112579/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (1,3,4),true,(315491/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (1,3,5),true,(19501/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (2,3,4),true,(25109/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (0,2,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound396 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (1,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound397 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (1,4,7),true,(307191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound398 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context38.given) :
    (⟨areaIndex (1,7,8),true,(160641/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage103Areas
