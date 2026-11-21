module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage15Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage28Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 28 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage28Areas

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
local notation "facts" => Context10.facts

theorem previous15 (hg : AllHold (SFact.Holds W) Context10.given) :
    AllHold (SFact.Holds W) Context7.given := by
  have hn : Context7.given.all (Context10.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(103009/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound16 S ht (previous15 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (210338265343/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(331761/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound38 S ht (previous15 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(154377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound40 S ht (previous15 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(328353/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound66 S ht (previous15 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(307091/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound68 S ht (previous15 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound78 S ht (previous15 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound85 S ht (previous15 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound105 S ht (previous15 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound114 S ht (previous15 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound122 S ht (previous15 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,8) false false [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(137963/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound166 S ht (previous15 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound193 S ht (previous15 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound202 S ht (previous15 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(161145221661/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (161145221661/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(47677/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound206 S ht (previous15 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound213 S ht (previous15 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(142353/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound224 S ht (previous15 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage28Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(142353/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,9),true,(47677/500000)⟩,
    ⟨areaIndex (4,6,8),false,(161145221661/250000000000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (3,4,6),true,(137963/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(115201/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(279/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115201/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(307091/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(328353/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(154377/500000)⟩,
    ⟨areaIndex (0,3,8),true,(331761/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(103009/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,2,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,3,4) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,4,7) 6
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (4,6,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,2,5,6)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,5,6,7)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,2,4,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (1,4,6,7)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,4,8,9)
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨7,0,4,5,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,3,6,8)
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,3,6,9)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,6,7,9)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (4,6,8,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation17 : Relation := .affine (1,2,5,6)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,3,4,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,5,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,5,6,7)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,4,8,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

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
    clause22]

def steps0 : List Step := [.regular ⟨.polynomial 0,[38,
    27,
    34],⟨areaIndex (1,2,4),true,(301201/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[37,
    22,
    35],⟨areaIndex (1,3,4),true,(323963/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    10,
    32],⟨areaIndex (1,4,7),true,(164237/500000)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    3,
    7],⟨areaIndex (4,6,9),false,(458581/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[2,
    8,
    37,
    21,
    22],⟨areaIndex (1,4,9),true,(21511/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[59,
    26,
    54,
    58,
    66,
    46,
    4],⟨areaIndex (1,2,6),true,(116013/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[60,
    27,
    55,
    59,
    65,
    41,
    3],⟨areaIndex (1,6,7),true,(29757/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[47,
    34,
    41,
    1,
    67,
    64,
    57],⟨areaIndex (0,5,6),true,(23357/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6),true,(23357/200000)⟩,
    ⟨areaIndex (1,6,7),true,(29757/250000)⟩,
    ⟨areaIndex (1,2,6),true,(116013/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(21511/200000)⟩,
    ⟨areaIndex (4,6,9),false,(458581/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(164237/500000)⟩,
    ⟨areaIndex (1,3,4),true,(323963/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(301201/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[47,
    31,
    39,
    2,
    5,
    34,
    18],⟨areaIndex (4,6,7),true,(15389/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,4,false⟩,[16,
    9,
    13,
    15,
    36,
    34],⟨areaIndex (2,4,9),false,(311079/500000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    65,
    33],⟨areaIndex (0,2,5),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 6,[3,
    58,
    13],⟨areaIndex (0,5,7),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 7,[46,
    6,
    39],⟨areaIndex (1,2,4),true,(302013/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[47,
    6,
    4],⟨areaIndex (1,4,7),true,(16757/50000)⟩⟩,
    .regular ⟨.polynomial 9,[43,
    9,
    18],⟨areaIndex (1,4,8),true,(58711/200000)⟩⟩,
    .regular ⟨.polynomial 10,[3,
    20,
    59,
    25,
    63],⟨areaIndex (5,7,8),true,(65939/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,7,8),true,(65939/500000)⟩,
    ⟨areaIndex (1,4,8),true,(58711/200000)⟩,
    ⟨areaIndex (1,4,7),true,(16757/50000)⟩,
    ⟨areaIndex (1,2,4),true,(302013/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(60557/200000)⟩,
    ⟨areaIndex (0,2,5),true,(60557/200000)⟩,
    ⟨areaIndex (2,4,9),false,(311079/500000)⟩,
    ⟨areaIndex (4,6,7),true,(15389/125000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 4,[14,
    20,
    1,
    33,
    34],⟨areaIndex (1,4,9),true,(110151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[71,
    38,
    66,
    70,
    78,
    58,
    4],⟨areaIndex (1,2,6),true,(116103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[72,
    39,
    67,
    71,
    77,
    53,
    4],⟨areaIndex (1,6,7),true,(23953/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[67,
    10,
    66,
    68,
    71,
    38,
    33],⟨areaIndex (3,6,8),true,(73269/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[68,
    11,
    67,
    69,
    71,
    37,
    33],⟨areaIndex (3,6,9),true,(1929/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[61,
    48,
    55,
    3,
    81,
    10,
    71],⟨areaIndex (0,5,6),true,(119827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[61,
    45,
    53,
    4,
    8,
    48,
    32],⟨areaIndex (4,6,7),true,(24793/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[41,
    27,
    35,
    40,
    38,
    33,
    7],⟨areaIndex (5,7,9),true,(49967/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,7,9),true,(49967/500000)⟩,
    ⟨areaIndex (4,6,7),true,(24793/200000)⟩,
    ⟨areaIndex (0,5,6),true,(119827/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(1929/15625)⟩,
    ⟨areaIndex (3,6,8),true,(73269/500000)⟩,
    ⟨areaIndex (1,6,7),true,(23953/200000)⟩,
    ⟨areaIndex (1,2,6),true,(116103/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(110151/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 5,[2,
    79,
    47],⟨areaIndex (0,2,5),true,(305827/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[78,
    71,
    5],⟨areaIndex (0,3,8),true,(166269/500000)⟩⟩,
    .regular ⟨.polynomial 12,[79,
    71,
    5],⟨areaIndex (0,3,9),true,(19341/62500)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    74,
    29],⟨areaIndex (0,5,7),true,(305827/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[62,
    10,
    55],⟨areaIndex (1,2,4),true,(302103/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[63,
    10,
    6],⟨areaIndex (1,4,7),true,(33673/100000)⟩⟩,
    .regular ⟨.polynomial 9,[59,
    13,
    34],⟨areaIndex (1,4,8),true,(296151/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[4,
    35,
    73,
    48,
    42],⟨areaIndex (0,4,9),true,(27901/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,9),true,(27901/250000)⟩,
    ⟨areaIndex (1,4,8),true,(296151/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(33673/100000)⟩,
    ⟨areaIndex (1,2,4),true,(302103/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(305827/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(19341/62500)⟩,
    ⟨areaIndex (0,3,8),true,(166269/500000)⟩,
    ⟨areaIndex (0,2,5),true,(305827/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 10,[4,
    37,
    76,
    42,
    80],⟨areaIndex (5,7,8),true,(132851/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[31,
    37,
    2,
    50,
    51],⟨areaIndex (1,4,9),true,(55307/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[90,
    57,
    12,
    89,
    2,
    58,
    43],⟨areaIndex (4,6,9),true,(95379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[91,
    58,
    13,
    90,
    78,
    57,
    11],⟨areaIndex (6,7,9),true,(7579/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[90,
    57,
    85,
    89,
    97,
    77,
    7],⟨areaIndex (1,2,6),true,(116113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[91,
    58,
    86,
    90,
    96,
    72,
    7],⟨areaIndex (1,6,7),true,(5997/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[86,
    15,
    85,
    87,
    12,
    57,
    52],⟨areaIndex (3,6,8),true,(73441/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[87,
    16,
    86,
    88,
    12,
    56,
    52],⟨areaIndex (3,6,9),true,(123767/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,9),true,(123767/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(73441/500000)⟩,
    ⟨areaIndex (1,6,7),true,(5997/50000)⟩,
    ⟨areaIndex (1,2,6),true,(116113/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(7579/62500)⟩,
    ⟨areaIndex (4,6,9),true,(95379/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(55307/500000)⟩,
    ⟨areaIndex (5,7,8),true,(132851/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[80,
    67,
    74,
    3,
    100,
    15,
    90],⟨areaIndex (0,5,6),true,(15027/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[80,
    64,
    72,
    4,
    11,
    67,
    51],⟨areaIndex (4,6,7),true,(15521/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[60,
    46,
    54,
    59,
    57,
    52,
    9],⟨areaIndex (5,7,9),true,(25027/250000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    98,
    66],⟨areaIndex (0,2,5),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 11,[97,
    90,
    5],⟨areaIndex (0,3,8),true,(166441/500000)⟩⟩,
    .regular ⟨.polynomial 12,[98,
    90,
    5],⟨areaIndex (0,3,9),true,(309767/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    93,
    48],⟨areaIndex (0,5,7),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 14,[94,
    92,
    11],⟨areaIndex (0,7,9),true,(4801/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,7,9),true,(4801/15625)⟩,
    ⟨areaIndex (0,5,7),true,(38277/125000)⟩,
    ⟨areaIndex (0,3,9),true,(309767/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(166441/500000)⟩,
    ⟨areaIndex (0,2,5),true,(38277/125000)⟩,
    ⟨areaIndex (5,7,9),true,(25027/250000)⟩,
    ⟨areaIndex (4,6,7),true,(15521/125000)⟩,
    ⟨areaIndex (0,5,6),true,(15027/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 7,[82,
    11,
    75],⟨areaIndex (1,2,4),true,(302113/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[83,
    11,
    7],⟨areaIndex (1,4,7),true,(84277/250000)⟩⟩,
    .regular ⟨.polynomial 9,[79,
    16,
    54],⟨areaIndex (1,4,8),true,(148307/500000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    16,
    51],⟨areaIndex (4,6,8),true,(281379/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[6,
    56,
    94,
    69,
    63],⟨areaIndex (0,4,9),true,(111691/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[6,
    58,
    97,
    63,
    101],⟨areaIndex (5,7,8),true,(8311/62500)⟩⟩,
    .regular ⟨.polynomial 4,[52,
    58,
    3,
    71,
    72],⟨areaIndex (1,4,9),true,(110697/1000000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    73] ⟨areaIndex (3,4,6),true,(17247/125000)⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6),true,(17247/125000)⟩,
    ⟨areaIndex (1,4,9),true,(110697/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(8311/62500)⟩,
    ⟨areaIndex (0,4,9),true,(111691/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(281379/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(148307/500000)⟩,
    ⟨areaIndex (1,4,7),true,(84277/250000)⟩,
    ⟨areaIndex (1,2,4),true,(302113/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[112,
    79,
    15,
    111,
    3,
    80,
    65],⟨areaIndex (4,6,9),true,(9539/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[113,
    80,
    16,
    112,
    9,
    79,
    14],⟨areaIndex (6,7,9),true,(121309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[112,
    2,
    107,
    111,
    119,
    99,
    9],⟨areaIndex (1,2,6),true,(58057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[113,
    3,
    108,
    112,
    118,
    94,
    9],⟨areaIndex (1,6,7),true,(59991/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[108,
    18,
    107,
    109,
    15,
    79,
    74],⟨areaIndex (3,6,8),true,(146987/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[109,
    19,
    108,
    110,
    15,
    78,
    74],⟨areaIndex (3,6,9),true,(61931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[102,
    89,
    96,
    3,
    122,
    18,
    112],⟨areaIndex (0,5,6),true,(60133/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[102,
    86,
    94,
    4,
    13,
    89,
    73],⟨areaIndex (4,6,7),true,(15527/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,7),true,(15527/125000)⟩,
    ⟨areaIndex (0,5,6),true,(60133/500000)⟩,
    ⟨areaIndex (3,6,9),true,(61931/500000)⟩,
    ⟨areaIndex (3,6,8),true,(146987/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(59991/500000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (6,7,9),true,(121309/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(9539/100000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[82,
    68,
    76,
    81,
    79,
    74,
    10],⟨areaIndex (5,7,9),true,(10013/100000)⟩⟩,
    .regular ⟨.polynomial 5,[2,
    120,
    88],⟨areaIndex (0,2,5),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 11,[119,
    112,
    5],⟨areaIndex (0,3,8),true,(332987/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[120,
    112,
    5],⟨areaIndex (0,3,9),true,(154931/500000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    115,
    70],⟨areaIndex (0,5,7),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 14,[116,
    114,
    11],⟨areaIndex (0,7,9),true,(307309/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[104,
    11,
    97],⟨areaIndex (1,2,4),true,(151057/500000)⟩⟩,
    .regular ⟨.polynomial 17,[102,
    12,
    94],⟨areaIndex (1,2,5),true,(151057/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,2,5),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,4),true,(151057/500000)⟩,
    ⟨areaIndex (0,7,9),true,(307309/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(153133/500000)⟩,
    ⟨areaIndex (0,3,9),true,(154931/500000)⟩,
    ⟨areaIndex (0,3,8),true,(332987/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(153133/500000)⟩,
    ⟨areaIndex (5,7,9),true,(10013/100000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 18,[106,
    108,
    16],⟨areaIndex (1,3,4),true,(40497/125000)⟩⟩,
    .regular ⟨.polynomial 8,[107,
    13,
    9],⟨areaIndex (1,4,7),true,(168599/500000)⟩⟩,
    .regular ⟨.polynomial 9,[103,
    19,
    78],⟨areaIndex (1,4,8),true,(296697/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[79,
    18,
    75],⟨areaIndex (4,6,8),true,(28139/100000)⟩⟩,
    .regular ⟨.polynomial 13,[8,
    80,
    118,
    93,
    87],⟨areaIndex (0,4,9),true,(111717/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[8,
    82,
    121,
    87,
    125],⟨areaIndex (5,7,8),true,(2078/15625)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    82,
    3,
    95,
    96],⟨areaIndex (1,4,9),true,(55357/500000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    97] ⟨areaIndex (3,4,6),true,(137981/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,6),true,(137981/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(55357/500000)⟩,
    ⟨areaIndex (5,7,8),true,(2078/15625)⟩,
    ⟨areaIndex (0,4,9),true,(111717/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(28139/100000)⟩,
    ⟨areaIndex (1,4,8),true,(296697/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(168599/500000)⟩,
    ⟨areaIndex (1,3,4),true,(40497/125000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[136,
    103,
    17,
    135,
    3,
    104,
    89],⟨areaIndex (4,6,9),true,(95393/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[137,
    104,
    18,
    136,
    11,
    103,
    16],⟨areaIndex (6,7,9),true,(121317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[136,
    2,
    131,
    135,
    141,
    117,
    8],⟨areaIndex (1,6,7),true,(14999/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[131,
    19,
    130,
    132,
    16,
    102,
    97],⟨areaIndex (3,6,8),true,(29403/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[132,
    20,
    131,
    133,
    16,
    101,
    97],⟨areaIndex (3,6,9),true,(123887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[125,
    112,
    119,
    26,
    145,
    19,
    135],⟨areaIndex (0,5,6),true,(7517/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[125,
    109,
    117,
    27,
    12,
    112,
    96],⟨areaIndex (4,6,7),true,(31057/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[105,
    91,
    99,
    104,
    102,
    97,
    9],⟨areaIndex (5,7,9),true,(100133/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,7,9),true,(100133/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(31057/250000)⟩,
    ⟨areaIndex (0,5,6),true,(7517/62500)⟩,
    ⟨areaIndex (3,6,9),true,(123887/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(29403/200000)⟩,
    ⟨areaIndex (1,6,7),true,(14999/125000)⟩,
    ⟨areaIndex (6,7,9),true,(121317/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(95393/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 5,[2,
    143,
    111],⟨areaIndex (0,2,5),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 11,[142,
    135,
    5],⟨areaIndex (0,3,8),true,(66603/200000)⟩⟩,
    .regular ⟨.polynomial 12,[143,
    135,
    5],⟨areaIndex (0,3,9),true,(309887/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[138,
    136,
    9],⟨areaIndex (0,7,9),true,(307317/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[126,
    128,
    12],⟨areaIndex (1,3,4),true,(323981/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[127,
    10,
    6],⟨areaIndex (1,4,7),true,(16861/50000)⟩⟩,
    .regular ⟨.polynomial 9,[123,
    15,
    98],⟨areaIndex (1,4,8),true,(148357/500000)⟩⟩,
    .regular ⟨.polynomial 15,[99,
    14,
    95],⟨areaIndex (4,6,8),true,(281393/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,8),true,(281393/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(148357/500000)⟩,
    ⟨areaIndex (1,4,7),true,(16861/50000)⟩,
    ⟨areaIndex (1,3,4),true,(323981/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(307317/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(309887/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(66603/200000)⟩,
    ⟨areaIndex (0,2,5),true,(9571/31250)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 13,[5,
    100,
    138,
    113,
    107],⟨areaIndex (0,4,9),true,(27931/250000)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    111,
    132,
    116,
    117],⟨areaIndex (1,3,8),true,(2441/25000)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    102,
    3,
    115,
    116],⟨areaIndex (1,4,9),true,(55359/500000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    117] ⟨areaIndex (3,4,6),true,(137983/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[156,
    123,
    14,
    155,
    3,
    124,
    109],⟨areaIndex (4,6,9),true,(47697/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[157,
    124,
    15,
    156,
    9,
    123,
    13],⟨areaIndex (6,7,9),true,(121319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[156,
    2,
    151,
    155,
    161,
    137,
    8],⟨areaIndex (1,6,7),true,(23999/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[151,
    16,
    150,
    152,
    13,
    122,
    117],⟨areaIndex (3,6,8),true,(147023/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,6,8),true,(147023/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (6,7,9),true,(121319/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(47697/500000)⟩,
    ⟨areaIndex (3,4,6),true,(137983/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(55359/500000)⟩,
    ⟨areaIndex (1,3,8),true,(2441/25000)⟩,
    ⟨areaIndex (0,4,9),true,(27931/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[152,
    17,
    151,
    153,
    13,
    121,
    117],⟨areaIndex (3,6,9),true,(61947/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[145,
    132,
    139,
    46,
    165,
    16,
    155],⟨areaIndex (0,5,6),true,(120273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[145,
    129,
    137,
    47,
    12,
    132,
    116],⟨areaIndex (4,6,7),true,(124231/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    162,
    130],⟨areaIndex (0,2,5),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[2,
    161,
    124],⟨areaIndex (0,3,5),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[162,
    155,
    5],⟨areaIndex (0,3,8),true,(333023/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[163,
    155,
    5],⟨areaIndex (0,3,9),true,(154947/500000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    158,
    113],⟨areaIndex (0,5,7),true,(306273/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(154947/500000)⟩,
    ⟨areaIndex (0,3,8),true,(333023/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(61947/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 14,[159,
    157,
    10],⟨areaIndex (0,7,9),true,(307319/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[147,
    149,
    13],⟨areaIndex (1,3,4),true,(323983/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[148,
    11,
    7],⟨areaIndex (1,4,7),true,(168613/500000)⟩⟩,
    .regular ⟨.polynomial 9,[144,
    16,
    119],⟨areaIndex (1,4,8),true,(148359/500000)⟩⟩,
    .regular ⟨.polynomial 21,[147,
    13,
    118],⟨areaIndex (1,5,7),true,(61199/200000)⟩⟩,
    .regular ⟨.polynomial 15,[121,
    16,
    117],⟨areaIndex (4,6,8),true,(140697/500000)⟩⟩,
    .regular ⟨.polynomial 10,[6,
    123,
    162,
    128,
    166],⟨areaIndex (5,7,8),true,(66497/500000)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    123,
    3,
    136,
    137],⟨areaIndex (1,4,9),true,(110719/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,4,9),true,(110719/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(66497/500000)⟩,
    ⟨areaIndex (4,6,8),true,(140697/500000)⟩,
    ⟨areaIndex (1,5,7),true,(61199/200000)⟩,
    ⟨areaIndex (1,4,8),true,(148359/500000)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,3,4),true,(323983/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(307319/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[168,
    13,
    167,
    169,
    10,
    139,
    134],⟨areaIndex (3,6,8),true,(5881/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[169,
    14,
    168,
    170,
    10,
    138,
    134],⟨areaIndex (3,6,9),true,(24779/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[140,
    126,
    134,
    139,
    137,
    132,
    3],⟨areaIndex (5,7,9),true,(50067/500000)⟩⟩,
    .regular ⟨.polynomial 11,[176,
    169,
    2],⟨areaIndex (0,3,8),true,(13321/40000)⟩⟩,
    .regular ⟨.polynomial 12,[177,
    169,
    2],⟨areaIndex (0,3,9),true,(61979/200000)⟩⟩,
    .regular ⟨.polynomial 9,[154,
    5,
    129],⟨areaIndex (1,4,8),true,(296719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[174,
    19,
    173,
    175,
    1,
    143,
    139],⟨areaIndex (3,6,9),true,(15487/125000)⟩⟩,
    .regular ⟨.polynomial 12,[180,
    172,
    0],⟨areaIndex (0,3,9),true,(38737/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,9),true,(38737/125000)⟩,
    ⟨areaIndex (3,6,9),true,(15487/125000)⟩,
    ⟨areaIndex (1,4,8),true,(296719/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(61979/200000)⟩,
    ⟨areaIndex (0,3,8),true,(13321/40000)⟩,
    ⟨areaIndex (5,7,9),true,(50067/500000)⟩,
    ⟨areaIndex (3,6,9),true,(24779/200000)⟩,
    ⟨areaIndex (3,6,8),true,(5881/40000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 13,[0,
    132,
    170,
    145,
    139],⟨areaIndex (0,4,9),true,(111727/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[171,
    0,
    133],⟨areaIndex (0,4,8),true,(297727/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,8),true,(297727/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(111727/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def bounds : List Endpoint := state16

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage28Coordinates.final_holds S ht hg
  have hs := Context10.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed61 S ht hg hbox hs,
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
      clause21_holds S hs,
      clause22_holds S hs,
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
  exact h17

theorem bound16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,2,3),true,(103009/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,7,8),true,(328353/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound195 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound215 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (6,7,8),true,(142353/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound257 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound387 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound388 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound444 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,3,8),true,(2441/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound449 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (6,7,9),true,(121319/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound450 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound456 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound457 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound465 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound467 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound474 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,7,9),true,(307319/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound475 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,3,4),true,(323983/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound476 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound478 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound479 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (4,6,8),true,(140697/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound489 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (3,6,8),true,(5881/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound496 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (5,7,9),true,(50067/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound497 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,3,8),true,(13321/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound501 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,4,8),true,(296719/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound505 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (3,6,9),true,(15487/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound507 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,3,9),true,(38737/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound508 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,4,9),true,(111727/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound511 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,4,8),true,(297727/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage28Areas
