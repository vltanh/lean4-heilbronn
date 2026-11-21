module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage23Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage31Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 31 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage31Areas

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
local notation "facts" => Context11.facts

theorem previous23 (hg : AllHold (SFact.Holds W) Context11.given) :
    AllHold (SFact.Holds W) Context9.given := by
  have hn : Context9.given.all (Context11.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(355463/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (355463/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(3454639413/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (3454639413/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(293498717377/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (293498717377/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(12403/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound16 S ht (previous23 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(154559/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound20 S ht (previous23 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound24 S ht (previous23 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(163303/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound86 S ht (previous23 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(355463/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (355463/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(24173/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound210 S ht (previous23 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(19391/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound222 S ht (previous23 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage31Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(19391/200000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(24173/250000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(355463/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(163303/500000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(314727/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(154559/500000)⟩,
    ⟨areaIndex (0,2,3),true,(12403/40000)⟩,
    ⟨areaIndex (0,1,9),false,(293498717377/500000000000)⟩,
    ⟨areaIndex (0,1,9),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),false,(3454639413/6250000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(355463/1000000)⟩]

def relation0 : Relation := .fan (1,4,9) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,5,9) 6
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨5,0,1,4,9⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def terms3 : SignedPoly := [((-1),[(1,4,9),
    (0,1,9)]),
    ((1023/1000),[(1,4,9)]),
    ((-1023/1000),[(0,4,9)])]
def clause3 : Clause := [(terms3.index facts).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation4 : Relation := .affine (0,2,3,6)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,2,6,8)
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,4,6,9)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,5,6,9)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨0,1,4,5,9⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7,
    clause8]

def steps0 : List Step := [.regular ⟨.polynomial 0,[10,
    3,
    7],⟨areaIndex (1,4,9),true,(70673/250000)⟩⟩,
    .regular ⟨.polynomial 1,[10,
    2,
    8],⟨areaIndex (1,5,9),true,(56591/200000)⟩⟩,
    .regular ⟨.polynomial 2,[31,
    6,
    20,
    0,
    13],⟨areaIndex (0,5,9),true,(98361/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    28] ⟨areaIndex (0,4,9),true,(120483/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[31,
    12,
    21,
    32,
    0,
    3,
    6],⟨areaIndex (4,6,9),true,(6477/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[32,
    13,
    22,
    33,
    2,
    3,
    5],⟨areaIndex (5,6,9),true,(62931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[31,
    13,
    21,
    34,
    30,
    20,
    12],⟨areaIndex (2,3,6),true,(127391/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[32,
    14,
    22,
    35,
    27,
    20,
    12],⟨areaIndex (2,6,8),true,(30617/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,8),true,(30617/250000)⟩,
    ⟨areaIndex (2,3,6),true,(127391/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(62931/500000)⟩,
    ⟨areaIndex (4,6,9),true,(6477/50000)⟩,
    ⟨areaIndex (0,4,9),true,(120483/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(98361/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(56591/200000)⟩,
    ⟨areaIndex (1,4,9),true,(70673/250000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 4,[27,
    30,
    1],⟨areaIndex (0,2,3),true,(313391/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[31,
    25,
    1],⟨areaIndex (0,2,8),true,(77117/250000)⟩⟩,
    .regular ⟨.polynomial 6,[20,
    17,
    5],⟨areaIndex (1,4,9),true,(15777/50000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    18,
    5],⟨areaIndex (1,5,9),true,(155931/500000)⟩⟩,
    .regular ⟨.polynomial 2,[41,
    16,
    30,
    0,
    23],⟨areaIndex (0,5,9),true,(26481/250000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    38] ⟨areaIndex (0,4,9),true,(134483/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[41,
    22,
    31,
    42,
    0,
    3,
    16],⟨areaIndex (4,6,9),true,(68711/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[42,
    23,
    32,
    43,
    2,
    3,
    15],⟨areaIndex (5,6,9),true,(65999/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,9),true,(65999/500000)⟩,
    ⟨areaIndex (4,6,9),true,(68711/500000)⟩,
    ⟨areaIndex (0,4,9),true,(134483/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(26481/250000)⟩,
    ⟨areaIndex (1,5,9),true,(155931/500000)⟩,
    ⟨areaIndex (1,4,9),true,(15777/50000)⟩,
    ⟨areaIndex (0,2,8),true,(77117/250000)⟩,
    ⟨areaIndex (0,2,3),true,(313391/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[41,
    23,
    31,
    44,
    7,
    30,
    22],⟨areaIndex (2,3,6),true,(127917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[42,
    24,
    32,
    45,
    7,
    30,
    22],⟨areaIndex (2,6,8),true,(127137/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[37,
    40,
    1],⟨areaIndex (0,2,3),true,(313917/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[41,
    35,
    1],⟨areaIndex (0,2,8),true,(313137/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[30,
    27,
    5],⟨areaIndex (1,4,9),true,(161711/500000)⟩⟩,
    .regular ⟨.polynomial 7,[30,
    28,
    5],⟨areaIndex (1,5,9),true,(158999/500000)⟩⟩,
    .regular ⟨.polynomial 8,[51,
    8,
    48,
    40,
    52],⟨areaIndex (0,5,9),true,(108179/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    48] ⟨areaIndex (0,4,9),true,(68921/500000)⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,9),true,(68921/500000)⟩,
    ⟨areaIndex (0,5,9),true,(108179/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(158999/500000)⟩,
    ⟨areaIndex (1,4,9),true,(161711/500000)⟩,
    ⟨areaIndex (0,2,8),true,(313137/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(313917/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(127137/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(127917/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[51,
    32,
    41,
    52,
    0,
    3,
    26],⟨areaIndex (4,6,9),true,(139313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[52,
    33,
    42,
    53,
    2,
    3,
    25],⟨areaIndex (5,6,9),true,(13341/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[51,
    33,
    41,
    54,
    7,
    40,
    32],⟨areaIndex (2,3,6),true,(16/125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[52,
    34,
    42,
    55,
    7,
    40,
    32],⟨areaIndex (2,6,8),true,(127877/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[47,
    50,
    1],⟨areaIndex (0,2,3),true,(157/500)⟩⟩,
    .regular ⟨.polynomial 5,[51,
    45,
    1],⟨areaIndex (0,2,8),true,(313877/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[40,
    37,
    5],⟨areaIndex (1,4,9),true,(325313/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[40,
    38,
    5],⟨areaIndex (1,5,9),true,(31941/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,5,9),true,(31941/100000)⟩,
    ⟨areaIndex (1,4,9),true,(325313/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(313877/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(157/500)⟩,
    ⟨areaIndex (2,6,8),true,(127877/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(16/125)⟩,
    ⟨areaIndex (5,6,9),true,(13341/100000)⟩,
    ⟨areaIndex (4,6,9),true,(139313/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 8,[61,
    8,
    58,
    50,
    62],⟨areaIndex (0,5,9),true,(54529/500000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    58] ⟨areaIndex (0,4,9),true,(17331/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[61,
    42,
    51,
    62,
    0,
    3,
    36],⟨areaIndex (4,6,9),true,(139767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[62,
    43,
    52,
    63,
    2,
    3,
    35],⟨areaIndex (5,6,9),true,(26759/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[61,
    43,
    51,
    64,
    7,
    50,
    42],⟨areaIndex (2,3,6),true,(128013/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[62,
    44,
    52,
    65,
    7,
    50,
    42],⟨areaIndex (2,6,8),true,(63997/500000)⟩⟩,
    .regular ⟨.polynomial 4,[57,
    60,
    1],⟨areaIndex (0,2,3),true,(314013/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[61,
    55,
    1],⟨areaIndex (0,2,8),true,(156997/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,8),true,(156997/500000)⟩,
    ⟨areaIndex (0,2,3),true,(314013/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(63997/500000)⟩,
    ⟨areaIndex (2,3,6),true,(128013/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(26759/200000)⟩,
    ⟨areaIndex (4,6,9),true,(139767/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(17331/125000)⟩,
    ⟨areaIndex (0,5,9),true,(54529/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 6,[50,
    47,
    5],⟨areaIndex (1,4,9),true,(325767/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[50,
    48,
    5],⟨areaIndex (1,5,9),true,(63959/200000)⟩⟩,
    .regular ⟨.polynomial 8,[71,
    8,
    68,
    60,
    72],⟨areaIndex (0,5,9),true,(109269/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    68] ⟨areaIndex (0,4,9),true,(138841/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[71,
    52,
    61,
    72,
    0,
    3,
    46],⟨areaIndex (4,6,9),true,(34969/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[72,
    53,
    62,
    73,
    2,
    3,
    45],⟨areaIndex (5,6,9),true,(16737/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[71,
    53,
    61,
    74,
    7,
    60,
    52],⟨areaIndex (2,3,6),true,(25603/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[72,
    54,
    62,
    75,
    7,
    60,
    52],⟨areaIndex (2,6,8),true,(32003/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,8),true,(32003/250000)⟩,
    ⟨areaIndex (2,3,6),true,(25603/200000)⟩,
    ⟨areaIndex (5,6,9),true,(16737/125000)⟩,
    ⟨areaIndex (4,6,9),true,(34969/250000)⟩,
    ⟨areaIndex (0,4,9),true,(138841/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(109269/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(63959/200000)⟩,
    ⟨areaIndex (1,4,9),true,(325767/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 4,[67,
    70,
    1],⟨areaIndex (0,2,3),true,(62803/200000)⟩⟩,
    .regular ⟨.polynomial 5,[71,
    65,
    1],⟨areaIndex (0,2,8),true,(78503/250000)⟩⟩,
    .regular ⟨.polynomial 6,[60,
    57,
    5],⟨areaIndex (1,4,9),true,(81469/250000)⟩⟩,
    .regular ⟨.polynomial 7,[60,
    58,
    5],⟨areaIndex (1,5,9),true,(39987/125000)⟩⟩,
    .regular ⟨.polynomial 8,[81,
    8,
    78,
    70,
    82],⟨areaIndex (0,5,9),true,(109319/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    78] ⟨areaIndex (0,4,9),true,(17361/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[81,
    62,
    71,
    82,
    0,
    3,
    56],⟨areaIndex (4,6,9),true,(69951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[82,
    63,
    72,
    83,
    2,
    3,
    55],⟨areaIndex (5,6,9),true,(133921/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,9),true,(133921/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(69951/500000)⟩,
    ⟨areaIndex (0,4,9),true,(17361/125000)⟩,
    ⟨areaIndex (0,5,9),true,(109319/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(39987/125000)⟩,
    ⟨areaIndex (1,4,9),true,(81469/250000)⟩,
    ⟨areaIndex (0,2,8),true,(78503/250000)⟩,
    ⟨areaIndex (0,2,3),true,(62803/200000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,2,3,false⟩,[81,
    63,
    71,
    84,
    7,
    70,
    62],⟨areaIndex (2,3,6),true,(8001/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[82,
    64,
    72,
    85,
    7,
    70,
    62],⟨areaIndex (2,6,8),true,(25603/200000)⟩⟩,
    .regular ⟨.polynomial 4,[77,
    80,
    1],⟨areaIndex (0,2,3),true,(9813/31250)⟩⟩,
    .regular ⟨.polynomial 5,[81,
    75,
    1],⟨areaIndex (0,2,8),true,(62803/200000)⟩⟩,
    .regular ⟨.polynomial 6,[70,
    67,
    5],⟨areaIndex (1,4,9),true,(162951/500000)⟩⟩,
    .regular ⟨.polynomial 7,[70,
    68,
    5],⟨areaIndex (1,5,9),true,(319921/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[91,
    8,
    88,
    80,
    92],⟨areaIndex (0,5,9),true,(27333/250000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    88] ⟨areaIndex (0,4,9),true,(138899/1000000)⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,9),true,(138899/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(27333/250000)⟩,
    ⟨areaIndex (1,5,9),true,(319921/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(162951/500000)⟩,
    ⟨areaIndex (0,2,8),true,(62803/200000)⟩,
    ⟨areaIndex (0,2,3),true,(9813/31250)⟩,
    ⟨areaIndex (2,6,8),true,(25603/200000)⟩,
    ⟨areaIndex (2,3,6),true,(8001/62500)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[91,
    72,
    81,
    92,
    0,
    3,
    66],⟨areaIndex (4,6,9),true,(34977/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[92,
    73,
    82,
    93,
    2,
    3,
    65],⟨areaIndex (5,6,9),true,(133927/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[91,
    73,
    81,
    94,
    6,
    79,
    71],⟨areaIndex (2,6,8),true,(8001/62500)⟩⟩,
    .regular ⟨.polynomial 5,[89,
    83,
    0],⟨areaIndex (0,2,8),true,(9813/31250)⟩⟩,
    .regular ⟨.polynomial 6,[78,
    75,
    3],⟨areaIndex (1,4,9),true,(81477/250000)⟩⟩,
    .regular ⟨.polynomial 7,[78,
    76,
    3],⟨areaIndex (1,5,9),true,(319927/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[99,
    6,
    96,
    88,
    100],⟨areaIndex (0,5,9),true,(21867/200000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [2,
    96] ⟨areaIndex (0,4,9),true,(138901/1000000)⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,9),true,(138901/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(21867/200000)⟩,
    ⟨areaIndex (1,5,9),true,(319927/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(81477/250000)⟩,
    ⟨areaIndex (0,2,8),true,(9813/31250)⟩,
    ⟨areaIndex (2,6,8),true,(8001/62500)⟩,
    ⟨areaIndex (5,6,9),true,(133927/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(34977/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[99,
    80,
    89,
    100,
    0,
    3,
    74],⟨areaIndex (4,6,9),true,(13991/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,5,9,true⟩,[100,
    81,
    90,
    101,
    2,
    3,
    73],⟨areaIndex (5,6,9),true,(133929/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[84,
    81,
    1],⟨areaIndex (1,4,9),true,(32591/100000)⟩⟩,
    .regular ⟨.polynomial 7,[84,
    82,
    1],⟨areaIndex (1,5,9),true,(319929/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [1,
    101] ⟨areaIndex (0,4,9),true,(69451/500000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,9),true,(69451/500000)⟩,
    ⟨areaIndex (1,5,9),true,(319929/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(32591/100000)⟩,
    ⟨areaIndex (5,6,9),true,(133929/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(13991/100000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def bounds : List Endpoint := state9

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage31Coordinates.final_holds S ht hg
  have hs := Context11.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed30 S ht hg hbox hs,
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
  have h10 := replayFast_sound hs S.domain.area_vars hc h9 checked9
  exact h10

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,5),true,(154559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,3,4),true,(163303/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound413 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,3),true,(9813/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound430 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (2,6,8),true,(8001/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound432 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,8),true,(9813/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound447 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,4,9),true,(32591/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound448 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,5,9),true,(319929/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound450 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,4,9),true,(69451/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage31Areas
