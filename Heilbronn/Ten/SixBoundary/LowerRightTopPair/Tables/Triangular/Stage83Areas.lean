module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage72Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage83Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 83 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage83Areas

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
local notation "facts" => Context29.facts

theorem previous72 (hg : AllHold (SFact.Holds W) Context29.given) :
    AllHold (SFact.Holds W) Context24.given := by
  have hn : Context24.given.all (Context29.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(20179280287/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (20179280287/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(42510861551/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,9) false false [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12])] (42510861551/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(15713/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound78 S ht (previous72 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(33029/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound84 S ht (previous72 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(69249/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound90 S ht (previous72 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(288173/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound94 S ht (previous72 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(64093/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound114 S ht (previous72 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound118 S ht (previous72 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(201779/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound120 S ht (previous72 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(72791/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound122 S ht (previous72 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (440215175497/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound154 S ht (previous72 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound168 S ht (previous72 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(15374359039/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,6,8) false false [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])] (15374359039/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound204 S ht (previous72 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound206 S ht (previous72 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound208 S ht (previous72 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound215 S ht (previous72 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound224 S ht (previous72 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage83Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(120273/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(137403/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩,
    ⟨areaIndex (3,6,8),false,(15374359039/31250000000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,6),true,(120273/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(72791/500000)⟩,
    ⟨areaIndex (1,7,8),true,(201779/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(115201/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(64093/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(288173/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(69249/500000)⟩,
    ⟨areaIndex (1,3,4),false,(223341/250000)⟩,
    ⟨areaIndex (1,2,9),true,(33029/250000)⟩,
    ⟨areaIndex (1,2,6),true,(15713/125000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),false,(42510861551/62500000000)⟩,
    ⟨areaIndex (0,4,8),false,(20179280287/25000000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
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

def relation3 : Relation := .fan (1,4,8) 6
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (1,4,9) 6
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨1,2,3,4,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def terms7 : SignedPoly := [((1),[(3,4,8),
    (3,6,8)]),
    ((1023/1000),[(3,4,8)]),
    ((1023/1000),[(4,6,8)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation8 : Relation := .affine (0,2,5,6)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,4,6,8)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,2,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,3,4,6)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,3,8,9)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,4,6,7)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,4,6,8)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,4,6,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((-1),[(1,3,8),
    (3,7,8)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(1,7,8)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation17 : Relation := .plucker ⟨3,1,4,8,9⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,4,6,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,8,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def terms21 : SignedPoly := [((1),[(0,3,8),
    (2,3,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,2,8)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,3,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (3,6,8,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def terms24 : SignedPoly := [((-1),[(0,3,8),
    (3,7,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,7,8)])]
def clause24 : Clause := [(terms24.index facts).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause25 : Clause := [(terms25.index facts).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(3,6,8),
    (3,7,8)]),
    ((1023/1000),[(3,6,8)]),
    ((1023/1000),[(6,7,8)])]
def clause26 : Clause := [(terms26.index facts).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .affine (0,4,6,7)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,2,5,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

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
    clause28]

def steps0 : List Step := [.regular ⟨.polynomial 0,[42,
    24,
    36],⟨areaIndex (1,2,4),true,(38963/125000)⟩⟩,
    .regular ⟨.polynomial 1,[40,
    19,
    37],⟨areaIndex (1,3,4),true,(351771/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[38,
    8,
    35],⟨areaIndex (1,4,7),true,(341459/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[39,
    8,
    35],⟨areaIndex (1,4,8),true,(323403/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[40,
    8,
    35],⟨areaIndex (1,4,9),true,(164237/500000)⟩⟩,
    .regular ⟨.polynomial 5,[50,
    1,
    4,
    42,
    45],⟨areaIndex (1,2,8),true,(134213/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    15,
    34,
    21,
    8],⟨areaIndex (1,3,9),true,(58439/500000)⟩⟩,
    .support 7 ⟨areaIndex (3,4,8),areaIndex (3,6,8),areaIndex (4,6,8),(1023/1000)⟩ [24,
    19] ⟨areaIndex (4,6,8),true,(144823/1000000)⟩]
def state0 : List Endpoint := [⟨areaIndex (4,6,8),true,(144823/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(58439/500000)⟩,
    ⟨areaIndex (1,2,8),true,(134213/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(164237/500000)⟩,
    ⟨areaIndex (1,4,8),true,(323403/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(341459/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(351771/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(38963/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[59,
    0,
    56,
    60,
    71,
    6,
    45],⟨areaIndex (1,3,6),true,(72651/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[60,
    1,
    57,
    61,
    69,
    4,
    37],⟨areaIndex (1,6,9),true,(12013/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[60,
    14,
    57,
    62,
    74,
    9,
    51],⟨areaIndex (1,2,6),true,(128251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[61,
    15,
    58,
    63,
    72,
    8,
    40],⟨areaIndex (1,6,7),true,(134161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[56,
    36,
    48,
    1,
    74,
    69,
    65],⟨areaIndex (0,5,6),true,(23357/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[56,
    34,
    47,
    2,
    11,
    40,
    32],⟨areaIndex (3,4,6),true,(126091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[57,
    35,
    48,
    3,
    11,
    37,
    22],⟨areaIndex (4,6,7),true,(124773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[58,
    36,
    49,
    4,
    10,
    37,
    22],⟨areaIndex (4,6,9),true,(15389/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,9),true,(15389/125000)⟩,
    ⟨areaIndex (4,6,7),true,(124773/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(126091/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(23357/200000)⟩,
    ⟨areaIndex (1,6,7),true,(134161/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128251/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(12013/100000)⟩,
    ⟨areaIndex (1,3,6),true,(72651/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[32,
    19,
    25,
    31,
    61,
    15,
    10],⟨areaIndex (1,2,9),true,(139363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[33,
    20,
    26,
    32,
    55,
    14,
    47],⟨areaIndex (1,7,9),true,(156723/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    74,
    39],⟨areaIndex (0,2,5),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 9,[71,
    67,
    11],⟨areaIndex (0,4,8),true,(330823/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[56,
    9,
    44],⟨areaIndex (1,2,4),true,(314251/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[57,
    12,
    7],⟨areaIndex (1,3,4),true,(364393/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[50,
    15,
    31],⟨areaIndex (1,3,8),true,(151439/500000)⟩⟩,
    .regular ⟨.polynomial 13,[59,
    11,
    8],⟨areaIndex (1,4,7),true,(175967/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,4,7),true,(175967/500000)⟩,
    ⟨areaIndex (1,3,8),true,(151439/500000)⟩,
    ⟨areaIndex (1,3,4),true,(364393/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(314251/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(330823/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(60557/200000)⟩,
    ⟨areaIndex (1,7,9),true,(156723/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(139363/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 14,[60,
    56,
    16],⟨areaIndex (1,4,8),true,(330823/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    15,
    9],⟨areaIndex (1,4,9),true,(168121/500000)⟩⟩,
    .regular ⟨.polynomial 5,[71,
    1,
    5,
    3,
    66],⟨areaIndex (1,2,8),true,(140979/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    36,
    55,
    42,
    29],⟨areaIndex (1,3,9),true,(119033/1000000)⟩⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [5,
    39] ⟨areaIndex (1,7,8),true,(53019/250000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[80,
    21,
    77,
    81,
    92,
    7,
    6],⟨areaIndex (1,3,6),true,(2969/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[81,
    22,
    78,
    82,
    90,
    4,
    58],⟨areaIndex (1,6,9),true,(4841/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[81,
    15,
    78,
    83,
    95,
    10,
    14],⟨areaIndex (1,2,6),true,(12959/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,6),true,(12959/100000)⟩,
    ⟨areaIndex (1,6,9),true,(4841/40000)⟩,
    ⟨areaIndex (1,3,6),true,(2969/20000)⟩,
    ⟨areaIndex (1,7,8),true,(53019/250000)⟩,
    ⟨areaIndex (1,3,9),true,(119033/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(140979/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(168121/500000)⟩,
    ⟨areaIndex (1,4,8),true,(330823/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[82,
    16,
    79,
    84,
    93,
    8,
    14],⟨areaIndex (1,6,7),true,(34279/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[77,
    57,
    69,
    1,
    95,
    14,
    86],⟨areaIndex (0,5,6),true,(119827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[77,
    55,
    68,
    2,
    12,
    61,
    53],⟨areaIndex (3,4,6),true,(25541/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[78,
    56,
    69,
    3,
    11,
    58,
    43],⟨areaIndex (4,6,7),true,(3941/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[79,
    57,
    70,
    4,
    10,
    58,
    43],⟨areaIndex (4,6,9),true,(62053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[53,
    40,
    46,
    52,
    82,
    16,
    10],⟨areaIndex (1,2,9),true,(4407/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[54,
    41,
    47,
    53,
    76,
    14,
    9],⟨areaIndex (1,7,9),true,(40107/250000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    95,
    60],⟨areaIndex (0,2,5),true,(305827/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,5),true,(305827/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(40107/250000)⟩,
    ⟨areaIndex (1,2,9),true,(4407/31250)⟩,
    ⟨areaIndex (4,6,9),true,(62053/500000)⟩,
    ⟨areaIndex (4,6,7),true,(3941/31250)⟩,
    ⟨areaIndex (3,4,6),true,(25541/200000)⟩,
    ⟨areaIndex (0,5,6),true,(119827/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(34279/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 10,[76,
    8,
    64],⟨areaIndex (1,2,4),true,(31559/100000)⟩⟩,
    .regular ⟨.polynomial 11,[77,
    11,
    6],⟨areaIndex (1,3,4),true,(73831/200000)⟩⟩,
    .regular ⟨.polynomial 12,[70,
    14,
    51],⟨areaIndex (1,3,8),true,(305033/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[79,
    10,
    7],⟨areaIndex (1,4,7),true,(89057/250000)⟩⟩,
    .regular ⟨.polynomial 15,[80,
    13,
    7],⟨areaIndex (1,4,9),true,(338131/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[90,
    20,
    4,
    2,
    85],⟨areaIndex (1,2,8),true,(28439/200000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    55,
    3,
    61,
    62],⟨areaIndex (1,3,9),true,(6013/50000)⟩⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    58] ⟨areaIndex (1,7,8),true,(42717/200000)⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,8),true,(42717/200000)⟩,
    ⟨areaIndex (1,3,9),true,(6013/50000)⟩,
    ⟨areaIndex (1,2,8),true,(28439/200000)⟩,
    ⟨areaIndex (1,4,9),true,(338131/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(89057/250000)⟩,
    ⟨areaIndex (1,3,8),true,(305033/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(73831/200000)⟩,
    ⟨areaIndex (1,2,4),true,(31559/100000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[99,
    40,
    96,
    100,
    111,
    6,
    5],⟨areaIndex (1,3,6),true,(149247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[100,
    41,
    97,
    101,
    109,
    4,
    77],⟨areaIndex (1,6,9),true,(121243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[100,
    13,
    97,
    102,
    114,
    9,
    12],⟨areaIndex (1,2,6),true,(13/100)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[101,
    14,
    98,
    103,
    112,
    7,
    12],⟨areaIndex (1,6,7),true,(13821/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[96,
    76,
    88,
    1,
    114,
    12,
    105],⟨areaIndex (0,5,6),true,(15027/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[96,
    74,
    87,
    2,
    11,
    80,
    72],⟨areaIndex (3,4,6),true,(64157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[97,
    75,
    88,
    3,
    10,
    77,
    62],⟨areaIndex (4,6,7),true,(126661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[98,
    76,
    89,
    4,
    10,
    77,
    62],⟨areaIndex (4,6,9),true,(124347/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,9),true,(124347/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(126661/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(64157/500000)⟩,
    ⟨areaIndex (0,5,6),true,(15027/125000)⟩,
    ⟨areaIndex (1,6,7),true,(13821/100000)⟩,
    ⟨areaIndex (1,2,6),true,(13/100)⟩,
    ⟨areaIndex (1,6,9),true,(121243/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(149247/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[72,
    59,
    65,
    71,
    101,
    15,
    10],⟨areaIndex (1,2,9),true,(3537/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[73,
    60,
    66,
    72,
    95,
    13,
    9],⟨areaIndex (1,7,9),true,(161463/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    114,
    79],⟨areaIndex (0,2,5),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 10,[95,
    8,
    83],⟨areaIndex (1,2,4),true,(79/250)⟩⟩,
    .regular ⟨.polynomial 11,[96,
    11,
    6],⟨areaIndex (1,3,4),true,(370561/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[89,
    14,
    70],⟨areaIndex (1,3,8),true,(15313/50000)⟩⟩,
    .regular ⟨.polynomial 13,[98,
    10,
    7],⟨areaIndex (1,4,7),true,(357871/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[99,
    13,
    7],⟨areaIndex (1,4,9),true,(33859/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,4,9),true,(33859/100000)⟩,
    ⟨areaIndex (1,4,7),true,(357871/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(15313/50000)⟩,
    ⟨areaIndex (1,3,4),true,(370561/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(79/250)⟩,
    ⟨areaIndex (0,2,5),true,(38277/125000)⟩,
    ⟨areaIndex (1,7,9),true,(161463/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(3537/25000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 5,[109,
    39,
    4,
    2,
    104],⟨areaIndex (1,2,8),true,(142769/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    74,
    3,
    80,
    81],⟨areaIndex (1,3,9),true,(12073/100000)⟩⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [4,
    77] ⟨areaIndex (1,7,8),true,(53611/250000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[118,
    59,
    115,
    119,
    130,
    6,
    5],⟨areaIndex (1,3,6),true,(149551/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[119,
    60,
    116,
    120,
    128,
    4,
    96],⟨areaIndex (1,6,9),true,(7581/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[119,
    13,
    116,
    121,
    133,
    9,
    12],⟨areaIndex (1,2,6),true,(130119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[120,
    14,
    117,
    122,
    131,
    7,
    12],⟨areaIndex (1,6,7),true,(8661/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[115,
    95,
    107,
    1,
    133,
    12,
    124],⟨areaIndex (0,5,6),true,(60133/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,6),true,(60133/500000)⟩,
    ⟨areaIndex (1,6,7),true,(8661/62500)⟩,
    ⟨areaIndex (1,2,6),true,(130119/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(7581/62500)⟩,
    ⟨areaIndex (1,3,6),true,(149551/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(53611/250000)⟩,
    ⟨areaIndex (1,3,9),true,(12073/100000)⟩,
    ⟨areaIndex (1,2,8),true,(142769/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[115,
    93,
    106,
    2,
    11,
    99,
    91],⟨areaIndex (3,4,6),true,(64247/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[116,
    94,
    107,
    3,
    10,
    96,
    81],⟨areaIndex (4,6,7),true,(126871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[117,
    95,
    108,
    4,
    10,
    96,
    81],⟨areaIndex (4,6,9),true,(62203/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[91,
    78,
    84,
    90,
    120,
    15,
    10],⟨areaIndex (1,2,9),true,(17707/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[92,
    79,
    85,
    91,
    114,
    13,
    9],⟨areaIndex (1,7,9),true,(16191/100000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    133,
    98],⟨areaIndex (0,2,5),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 18,[130,
    125,
    3],⟨areaIndex (0,4,9),true,(155203/500000)⟩⟩,
    .regular ⟨.polynomial 10,[115,
    9,
    103],⟨areaIndex (1,2,4),true,(316119/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,2,4),true,(316119/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(155203/500000)⟩,
    ⟨areaIndex (0,2,5),true,(153133/500000)⟩,
    ⟨areaIndex (1,7,9),true,(16191/100000)⟩,
    ⟨areaIndex (1,2,9),true,(17707/125000)⟩,
    ⟨areaIndex (4,6,9),true,(62203/500000)⟩,
    ⟨areaIndex (4,6,7),true,(126871/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(64247/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 11,[116,
    12,
    7],⟨areaIndex (1,3,4),true,(74209/200000)⟩⟩,
    .regular ⟨.polynomial 12,[109,
    15,
    90],⟨areaIndex (1,3,8),true,(30673/100000)⟩⟩,
    .regular ⟨.polynomial 13,[118,
    11,
    8],⟨areaIndex (1,4,7),true,(358447/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[119,
    14,
    8],⟨areaIndex (1,4,9),true,(169351/500000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    93,
    130,
    99,
    86],⟨areaIndex (0,3,9),true,(27967/250000)⟩⟩,
    .regular ⟨.polynomial 5,[130,
    60,
    5,
    3,
    125],⟨areaIndex (1,2,8),true,(2234/15625)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    95,
    4,
    101,
    102],⟨areaIndex (1,3,9),true,(1209/10000)⟩⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [5,
    98] ⟨areaIndex (1,7,8),true,(214773/1000000)⟩]
def state10 : List Endpoint := [⟨areaIndex (1,7,8),true,(214773/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(1209/10000)⟩,
    ⟨areaIndex (1,2,8),true,(2234/15625)⟩,
    ⟨areaIndex (0,3,9),true,(27967/250000)⟩,
    ⟨areaIndex (1,4,9),true,(169351/500000)⟩,
    ⟨areaIndex (1,4,7),true,(358447/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(30673/100000)⟩,
    ⟨areaIndex (1,3,4),true,(74209/200000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[139,
    80,
    136,
    140,
    151,
    7,
    6],⟨areaIndex (1,3,6),true,(7483/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[140,
    81,
    137,
    141,
    149,
    5,
    117],⟨areaIndex (1,6,9),true,(121309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[140,
    15,
    137,
    142,
    154,
    10,
    14],⟨areaIndex (1,2,6),true,(130159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[141,
    16,
    138,
    143,
    152,
    8,
    14],⟨areaIndex (1,6,7),true,(34679/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[136,
    116,
    128,
    1,
    154,
    14,
    145],⟨areaIndex (0,5,6),true,(7517/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[136,
    114,
    127,
    2,
    12,
    120,
    112],⟨areaIndex (3,4,6),true,(32139/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[137,
    115,
    128,
    3,
    11,
    117,
    102],⟨areaIndex (4,6,7),true,(25389/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[138,
    116,
    129,
    4,
    11,
    117,
    102],⟨areaIndex (4,6,9),true,(6221/50000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,9),true,(6221/50000)⟩,
    ⟨areaIndex (4,6,7),true,(25389/200000)⟩,
    ⟨areaIndex (3,4,6),true,(32139/250000)⟩,
    ⟨areaIndex (0,5,6),true,(7517/62500)⟩,
    ⟨areaIndex (1,6,7),true,(34679/250000)⟩,
    ⟨areaIndex (1,2,6),true,(130159/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(121309/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(7483/50000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[112,
    99,
    105,
    111,
    141,
    16,
    10],⟨areaIndex (1,2,9),true,(70857/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[113,
    100,
    106,
    112,
    135,
    14,
    9],⟨areaIndex (1,7,9),true,(162071/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    154,
    119],⟨areaIndex (0,2,5),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 20,[145,
    14,
    108],⟨areaIndex (0,3,8),true,(74467/250000)⟩⟩,
    .regular ⟨.polynomial 18,[152,
    147,
    4],⟨areaIndex (0,4,9),true,(15521/50000)⟩⟩,
    .regular ⟨.polynomial 10,[137,
    10,
    125],⟨areaIndex (1,2,4),true,(316159/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[138,
    13,
    8],⟨areaIndex (1,3,4),true,(23201/62500)⟩⟩,
    .regular ⟨.polynomial 12,[131,
    16,
    112],⟨areaIndex (1,3,8),true,(3069/10000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,3,8),true,(3069/10000)⟩,
    ⟨areaIndex (1,3,4),true,(23201/62500)⟩,
    ⟨areaIndex (1,2,4),true,(316159/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(15521/50000)⟩,
    ⟨areaIndex (0,3,8),true,(74467/250000)⟩,
    ⟨areaIndex (0,2,5),true,(9571/31250)⟩,
    ⟨areaIndex (1,7,9),true,(162071/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(70857/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 13,[140,
    12,
    9],⟨areaIndex (1,4,7),true,(358661/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[141,
    15,
    9],⟨areaIndex (1,4,9),true,(338729/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    115,
    152,
    121,
    108],⟨areaIndex (0,3,9),true,(1748/15625)⟩⟩,
    .regular ⟨.polynomial 5,[152,
    82,
    5,
    3,
    147],⟨areaIndex (1,2,8),true,(2861/20000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    117,
    4,
    123,
    124],⟨areaIndex (1,3,9),true,(120961/1000000)⟩⟩,
    .support 21 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [9,
    134] ⟨areaIndex (0,2,8),true,(16969/100000)⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [6,
    121] ⟨areaIndex (1,7,8),true,(53723/250000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[162,
    103,
    159,
    163,
    174,
    8,
    7],⟨areaIndex (1,3,6),true,(1497/10000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,6),true,(1497/10000)⟩,
    ⟨areaIndex (1,7,8),true,(53723/250000)⟩,
    ⟨areaIndex (0,2,8),true,(16969/100000)⟩,
    ⟨areaIndex (1,3,9),true,(120961/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(2861/20000)⟩,
    ⟨areaIndex (0,3,9),true,(1748/15625)⟩,
    ⟨areaIndex (1,4,9),true,(338729/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(358661/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[163,
    104,
    160,
    164,
    172,
    6,
    140],⟨areaIndex (1,6,9),true,(3791/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[163,
    17,
    160,
    165,
    177,
    11,
    16],⟨areaIndex (1,2,6),true,(130173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[164,
    18,
    161,
    166,
    175,
    9,
    16],⟨areaIndex (1,6,7),true,(138767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[159,
    139,
    151,
    1,
    177,
    16,
    168],⟨areaIndex (0,5,6),true,(120273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[159,
    137,
    150,
    2,
    13,
    143,
    135],⟨areaIndex (3,4,6),true,(64289/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[160,
    138,
    151,
    3,
    12,
    140,
    125],⟨areaIndex (4,6,7),true,(31743/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[161,
    139,
    152,
    4,
    12,
    140,
    125],⟨areaIndex (4,6,9),true,(15553/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[154,
    1,
    4,
    155,
    10,
    134,
    129],⟨areaIndex (3,6,9),true,(48487/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,6,9),true,(48487/500000)⟩,
    ⟨areaIndex (4,6,9),true,(15553/125000)⟩,
    ⟨areaIndex (4,6,7),true,(31743/250000)⟩,
    ⟨areaIndex (3,4,6),true,(64289/500000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(138767/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(130173/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(3791/31250)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[136,
    123,
    129,
    135,
    179,
    178,
    10],⟨areaIndex (0,2,9),true,(69929/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[137,
    124,
    130,
    136,
    166,
    19,
    13],⟨areaIndex (1,2,9),true,(70867/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[138,
    125,
    131,
    137,
    160,
    17,
    11],⟨areaIndex (1,7,9),true,(16213/100000)⟩⟩,
    .regular ⟨.polynomial 8,[7,
    179,
    144],⟨areaIndex (0,2,5),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[8,
    179,
    138],⟨areaIndex (0,3,5),true,(306273/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[171,
    18,
    134],⟨areaIndex (0,3,8),true,(18617/62500)⟩⟩,
    .regular ⟨.polynomial 10,[162,
    12,
    150],⟨areaIndex (1,2,4),true,(316173/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[163,
    15,
    10],⟨areaIndex (1,3,4),true,(185639/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,3,4),true,(185639/500000)⟩,
    ⟨areaIndex (1,2,4),true,(316173/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(18617/62500)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(16213/100000)⟩,
    ⟨areaIndex (1,2,9),true,(70867/500000)⟩,
    ⟨areaIndex (0,2,9),true,(69929/500000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 12,[156,
    19,
    137],⟨areaIndex (1,3,8),true,(306961/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[165,
    14,
    11],⟨areaIndex (1,4,7),true,(358739/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[166,
    17,
    11],⟨areaIndex (1,4,9),true,(21171/62500)⟩⟩,
    .regular ⟨.polynomial 23,[140,
    11,
    131],⟨areaIndex (3,6,8),true,(141487/500000)⟩⟩,
    .regular ⟨.polynomial 5,[177,
    107,
    5,
    3,
    172],⟨areaIndex (1,2,8),true,(35769/250000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    142,
    4,
    148,
    149],⟨areaIndex (1,3,9),true,(60491/500000)⟩⟩,
    .support 24 ⟨areaIndex (0,3,8),areaIndex (3,7,8),areaIndex (0,7,8),(1023/1000)⟩ [8,
    145] ⟨areaIndex (0,7,8),true,(208571/1000000)⟩,
    .support 25 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [3,
    160] ⟨areaIndex (2,6,8),true,(32241/200000)⟩]
def state16 : List Endpoint := [⟨areaIndex (2,6,8),true,(32241/200000)⟩,
    ⟨areaIndex (0,7,8),true,(208571/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(60491/500000)⟩,
    ⟨areaIndex (1,2,8),true,(35769/250000)⟩,
    ⟨areaIndex (3,6,8),true,(141487/500000)⟩,
    ⟨areaIndex (1,4,9),true,(21171/62500)⟩,
    ⟨areaIndex (1,4,7),true,(358739/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(306961/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [7,
    147] ⟨areaIndex (1,7,8),true,(42987/200000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[188,
    129,
    185,
    189,
    200,
    9,
    8],⟨areaIndex (1,3,6),true,(74857/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[189,
    130,
    186,
    190,
    198,
    7,
    166],⟨areaIndex (1,6,9),true,(121313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[189,
    20,
    186,
    191,
    203,
    12,
    17],⟨areaIndex (1,2,6),true,(130177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[190,
    21,
    187,
    192,
    201,
    10,
    17],⟨areaIndex (1,6,7),true,(69393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[184,
    162,
    175,
    1,
    13,
    168,
    160],⟨areaIndex (3,4,6),true,(64293/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[185,
    163,
    176,
    2,
    12,
    165,
    150],⟨areaIndex (4,6,7),true,(63491/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[178,
    0,
    2,
    179,
    9,
    158,
    153],⟨areaIndex (3,6,9),true,(96977/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,9),true,(96977/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(63491/500000)⟩,
    ⟨areaIndex (3,4,6),true,(64293/500000)⟩,
    ⟨areaIndex (1,6,7),true,(69393/500000)⟩,
    ⟨areaIndex (1,2,6),true,(130177/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(121313/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(74857/500000)⟩,
    ⟨areaIndex (1,7,8),true,(42987/200000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[160,
    147,
    153,
    159,
    189,
    17,
    11],⟨areaIndex (1,2,9),true,(141741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[161,
    148,
    154,
    160,
    183,
    15,
    8],⟨areaIndex (1,7,9),true,(20269/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[162,
    149,
    155,
    161,
    172,
    170,
    10],⟨areaIndex (2,6,9),true,(52583/500000)⟩⟩,
    .regular ⟨.polynomial 10,[183,
    7,
    171],⟨areaIndex (1,2,4),true,(316177/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[184,
    10,
    6],⟨areaIndex (1,3,4),true,(3713/10000)⟩⟩,
    .regular ⟨.polynomial 12,[177,
    15,
    158],⟨areaIndex (1,3,8),true,(153491/500000)⟩⟩,
    .regular ⟨.polynomial 13,[186,
    9,
    7],⟨areaIndex (1,4,7),true,(22423/62500)⟩⟩,
    .regular ⟨.polynomial 15,[187,
    12,
    32],⟨areaIndex (1,4,9),true,(338737/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,4,9),true,(338737/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(22423/62500)⟩,
    ⟨areaIndex (1,3,8),true,(153491/500000)⟩,
    ⟨areaIndex (1,3,4),true,(3713/10000)⟩,
    ⟨areaIndex (1,2,4),true,(316177/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(52583/500000)⟩,
    ⟨areaIndex (1,7,9),true,(20269/125000)⟩,
    ⟨areaIndex (1,2,9),true,(141741/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 23,[161,
    8,
    152],⟨areaIndex (3,6,8),true,(282977/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    162,
    3,
    168,
    169],⟨areaIndex (1,3,9),true,(12099/100000)⟩⟩,
    .support 26 ⟨areaIndex (3,6,8),areaIndex (3,7,8),areaIndex (6,7,8),(1023/1000)⟩ [1,
    165] ⟨areaIndex (6,7,8),true,(198141/1000000)⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [5,
    166] ⟨areaIndex (1,7,8),true,(214949/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[207,
    148,
    204,
    208,
    219,
    7,
    6],⟨areaIndex (1,3,6),true,(149719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[207,
    38,
    204,
    209,
    221,
    9,
    12],⟨areaIndex (1,2,6),true,(130179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[208,
    39,
    205,
    210,
    219,
    7,
    12],⟨areaIndex (1,6,7),true,(138793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[202,
    180,
    193,
    1,
    10,
    186,
    178],⟨areaIndex (3,4,6),true,(128589/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,6),true,(128589/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(138793/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(130179/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(149719/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(214949/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(198141/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(12099/100000)⟩,
    ⟨areaIndex (3,6,8),true,(282977/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[203,
    181,
    194,
    2,
    9,
    183,
    168],⟨areaIndex (4,6,7),true,(63493/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[204,
    182,
    195,
    3,
    9,
    183,
    168],⟨areaIndex (4,6,9),true,(4977/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[178,
    165,
    171,
    177,
    200,
    11,
    6],⟨areaIndex (1,7,9),true,(2027/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[179,
    166,
    172,
    178,
    176,
    2,
    8],⟨areaIndex (6,7,9),true,(117817/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[216,
    213,
    3],⟨areaIndex (0,4,7),true,(156493/500000)⟩⟩,
    .regular ⟨.polynomial 10,[201,
    7,
    189],⟨areaIndex (1,2,4),true,(316179/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[202,
    9,
    6],⟨areaIndex (1,3,4),true,(92827/250000)⟩⟩,
    .regular ⟨.polynomial 12,[195,
    13,
    176],⟨areaIndex (1,3,8),true,(30699/100000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,3,8),true,(30699/100000)⟩,
    ⟨areaIndex (1,3,4),true,(92827/250000)⟩,
    ⟨areaIndex (1,2,4),true,(316179/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(156493/500000)⟩,
    ⟨areaIndex (6,7,9),true,(117817/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(2027/12500)⟩,
    ⟨areaIndex (4,6,9),true,(4977/40000)⟩,
    ⟨areaIndex (4,6,7),true,(63493/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 13,[204,
    9,
    7],⟨areaIndex (1,4,7),true,(358779/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[205,
    30,
    7],⟨areaIndex (1,4,9),true,(169369/500000)⟩⟩,
    .regular ⟨.polynomial 17,[3,
    179,
    2,
    185,
    186],⟨areaIndex (1,3,9),true,(120993/1000000)⟩⟩,
    .support 16 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [3,
    182] ⟨areaIndex (1,7,8),true,(42991/200000)⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[223,
    164,
    220,
    224,
    235,
    5,
    4],⟨areaIndex (1,3,6),true,(149721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[223,
    11,
    220,
    225,
    234,
    4,
    10],⟨areaIndex (1,6,7),true,(34699/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[217,
    195,
    208,
    16,
    7,
    201,
    193],⟨areaIndex (3,4,6),true,(12859/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[218,
    196,
    209,
    17,
    6,
    198,
    183],⟨areaIndex (4,6,7),true,(31747/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,7),true,(31747/250000)⟩,
    ⟨areaIndex (3,4,6),true,(12859/100000)⟩,
    ⟨areaIndex (1,6,7),true,(34699/250000)⟩,
    ⟨areaIndex (1,3,6),true,(149721/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(42991/200000)⟩,
    ⟨areaIndex (1,3,9),true,(120993/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(169369/500000)⟩,
    ⟨areaIndex (1,4,7),true,(358779/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[211,
    0,
    2,
    212,
    5,
    191,
    186],⟨areaIndex (3,6,9),true,(96979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[193,
    180,
    186,
    192,
    231,
    12,
    42],⟨areaIndex (0,7,9),true,(19107/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[194,
    181,
    187,
    193,
    216,
    9,
    6],⟨areaIndex (1,7,9),true,(162163/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[231,
    228,
    3],⟨areaIndex (0,4,7),true,(78247/250000)⟩⟩,
    .regular ⟨.polynomial 11,[216,
    7,
    5],⟨areaIndex (1,3,4),true,(371311/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[209,
    10,
    190],⟨areaIndex (1,3,8),true,(306993/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[218,
    8,
    6],⟨areaIndex (1,4,7),true,(5606/15625)⟩⟩,
    .regular ⟨.polynomial 23,[192,
    6,
    183],⟨areaIndex (3,6,8),true,(282979/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,6,8),true,(282979/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(5606/15625)⟩,
    ⟨areaIndex (1,3,8),true,(306993/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(371311/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(78247/250000)⟩,
    ⟨areaIndex (1,7,9),true,(162163/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(19107/125000)⟩,
    ⟨areaIndex (3,6,9),true,(96979/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 5,[229,
    159,
    18,
    2,
    224],⟨areaIndex (1,2,8),true,(143089/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    194,
    3,
    200,
    201],⟨areaIndex (1,3,9),true,(60497/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[236,
    24,
    233,
    238,
    247,
    3,
    7],⟨areaIndex (1,6,7),true,(138797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,2,false⟩,[203,
    190,
    196,
    202,
    232,
    21,
    2],⟨areaIndex (1,2,9),true,(28349/200000)⟩⟩,
    .regular ⟨.polynomial 12,[216,
    2,
    197],⟨areaIndex (1,3,8),true,(153497/500000)⟩⟩,
    .regular ⟨.polynomial 13,[225,
    2,
    13],⟨areaIndex (1,4,7),true,(71757/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[240,
    28,
    237,
    242,
    254,
    24,
    2],⟨areaIndex (1,2,6),true,(6509/50000)⟩⟩,
    .regular ⟨.polynomial 10,[227,
    0,
    215],⟨areaIndex (1,2,4),true,(15809/50000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,2,4),true,(15809/50000)⟩,
    ⟨areaIndex (1,2,6),true,(6509/50000)⟩,
    ⟨areaIndex (1,4,7),true,(71757/200000)⟩,
    ⟨areaIndex (1,3,8),true,(153497/500000)⟩,
    ⟨areaIndex (1,2,9),true,(28349/200000)⟩,
    ⟨areaIndex (1,6,7),true,(138797/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(60497/500000)⟩,
    ⟨areaIndex (1,2,8),true,(143089/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 28,[226,
    1,
    213],⟨areaIndex (1,2,5),true,(15809/50000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,2,5),true,(15809/50000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def bounds : List Endpoint := state24

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage83Coordinates.final_holds S ht hg
  have hs := Context29.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed64 S ht hg hbox hs,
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
      clause21_holds S hs,
      clause22_holds S hs,
      clause23_holds S hs,
      clause24_holds S hs,
      clause25_holds S hs,
      clause26_holds S hs,
      clause27_holds S hs,
      clause28_holds S hs,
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
  exact h25

theorem bound156 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound247 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,6,8),true,(144823/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound286 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,4,8),true,(330823/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound500 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound506 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,2,9),true,(69929/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound515 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound517 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound553 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (2,6,9),true,(52583/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound580 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,6,9),true,(4977/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound585 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (6,7,9),true,(117817/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound598 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,4,9),true,(169369/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound608 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (3,4,6),true,(12859/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound609 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,6,7),true,(31747/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound611 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,7,9),true,(19107/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound615 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,4,7),true,(78247/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound616 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,3,4),true,(371311/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound621 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (3,6,8),true,(282979/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound627 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,9),true,(28349/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound629 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,3,8),true,(153497/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound630 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,4,7),true,(71757/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound634 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,6),true,(6509/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound635 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,4),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound636 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,5),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage83Areas
