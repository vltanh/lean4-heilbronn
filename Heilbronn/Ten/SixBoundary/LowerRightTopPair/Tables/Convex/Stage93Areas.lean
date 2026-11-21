module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage38Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage93Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 93 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage93Areas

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

theorem previous38 (hg : AllHold (SFact.Holds W) Context29.given) :
    AllHold (SFact.Holds W) Context13.given := by
  have hn : Context13.given.all (Context29.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(18223/31250)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (18223/31250)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(22363/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (22363/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound68 S ht (previous38 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound70 S ht (previous38 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),false,(95904327697/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,9) false false [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12])] (95904327697/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(53339/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound192 S ht (previous38 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage93Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(46737/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound218 S ht (previous38 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(46737/500000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(53339/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),false,(95904327697/250000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(14429/125000)⟩,
    ⟨areaIndex (1,2,5),true,(37679/125000)⟩,
    ⟨areaIndex (0,7,8),true,(279/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),false,(22363/50000)⟩,
    ⟨areaIndex (0,3,7),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,2,3),false,(18223/31250)⟩]

def relation0 : Relation := .fan (0,4,7) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,7,9) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,3,6,7)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,4,6,7)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,6,7,8)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,6,7,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨3,0,7,8,9⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6]

def steps0 : List Step := [.regular ⟨.polynomial 0,[21,
    3,
    19],⟨areaIndex (0,4,7),true,(146339/500000)⟩⟩,
    .regular ⟨.polynomial 1,[20,
    1,
    18],⟨areaIndex (0,7,9),true,(139737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[29,
    13,
    22,
    28,
    26,
    15,
    10],⟨areaIndex (3,6,7),true,(118273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[30,
    14,
    23,
    29,
    2,
    15,
    7],⟨areaIndex (4,6,7),true,(120131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[31,
    15,
    24,
    30,
    20,
    14,
    6],⟨areaIndex (6,7,8),true,(118273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[32,
    16,
    25,
    31,
    3,
    14,
    6],⟨areaIndex (6,7,9),true,(118337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,3,true⟩,[29,
    3,
    25,
    31,
    34,
    19],⟨areaIndex (2,3,6),false,(321293/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    26,
    4],⟨areaIndex (0,3,7),true,(304273/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,7),true,(304273/1000000)⟩,
    ⟨areaIndex (2,3,6),false,(321293/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(118337/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(118273/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120131/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(118273/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(139737/500000)⟩,
    ⟨areaIndex (0,4,7),true,(146339/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 3,[29,
    27,
    4],⟨areaIndex (0,4,7),true,(306131/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[28,
    27,
    4],⟨areaIndex (0,7,8),true,(304273/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[29,
    27,
    4],⟨areaIndex (0,7,9),true,(304337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[38,
    22,
    31,
    37,
    3,
    24,
    19],⟨areaIndex (3,6,7),true,(121707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[39,
    23,
    32,
    38,
    3,
    24,
    16],⟨areaIndex (4,6,7),true,(121959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[40,
    24,
    33,
    39,
    3,
    23,
    15],⟨areaIndex (6,7,8),true,(121707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[41,
    25,
    34,
    40,
    3,
    23,
    15],⟨areaIndex (6,7,9),true,(24343/200000)⟩⟩,
    .regular ⟨.polynomial 2,[40,
    34,
    3],⟨areaIndex (0,3,7),true,(307707/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,7),true,(307707/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(24343/200000)⟩,
    ⟨areaIndex (6,7,8),true,(121707/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(121959/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(121707/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(304337/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(304273/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(306131/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 3,[37,
    35,
    3],⟨areaIndex (0,4,7),true,(307959/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[36,
    35,
    3],⟨areaIndex (0,7,8),true,(307707/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[37,
    35,
    3],⟨areaIndex (0,7,9),true,(61543/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[46,
    30,
    39,
    45,
    3,
    32,
    27],⟨areaIndex (3,6,7),true,(122173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[47,
    31,
    40,
    46,
    3,
    32,
    24],⟨areaIndex (4,6,7),true,(122207/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[48,
    32,
    41,
    47,
    3,
    31,
    23],⟨areaIndex (6,7,8),true,(122173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[49,
    33,
    42,
    48,
    3,
    31,
    23],⟨areaIndex (6,7,9),true,(61087/500000)⟩⟩,
    .regular ⟨.polynomial 2,[48,
    42,
    3],⟨areaIndex (0,3,7),true,(308173/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,7),true,(308173/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(61087/500000)⟩,
    ⟨areaIndex (6,7,8),true,(122173/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(122207/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(122173/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(61543/200000)⟩,
    ⟨areaIndex (0,7,8),true,(307707/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(307959/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 3,[45,
    43,
    3],⟨areaIndex (0,4,7),true,(308207/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[44,
    43,
    3],⟨areaIndex (0,7,8),true,(308173/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[45,
    43,
    3],⟨areaIndex (0,7,9),true,(154087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[54,
    38,
    47,
    53,
    3,
    40,
    35],⟨areaIndex (3,6,7),true,(30559/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[55,
    39,
    48,
    54,
    3,
    40,
    32],⟨areaIndex (4,6,7),true,(122241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[56,
    40,
    49,
    55,
    3,
    39,
    31],⟨areaIndex (6,7,8),true,(30559/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[57,
    41,
    50,
    56,
    3,
    39,
    31],⟨areaIndex (6,7,9),true,(122237/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[56,
    50,
    3],⟨areaIndex (0,3,7),true,(77059/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,7),true,(77059/250000)⟩,
    ⟨areaIndex (6,7,9),true,(122237/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(30559/250000)⟩,
    ⟨areaIndex (4,6,7),true,(122241/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(30559/250000)⟩,
    ⟨areaIndex (0,7,9),true,(154087/500000)⟩,
    ⟨areaIndex (0,7,8),true,(308173/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(308207/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 3,[53,
    51,
    3],⟨areaIndex (0,4,7),true,(308241/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[52,
    51,
    3],⟨areaIndex (0,7,8),true,(77059/250000)⟩⟩,
    .regular ⟨.polynomial 5,[53,
    51,
    3],⟨areaIndex (0,7,9),true,(308237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[62,
    46,
    55,
    61,
    3,
    48,
    43],⟨areaIndex (3,6,7),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[63,
    47,
    56,
    62,
    3,
    48,
    40],⟨areaIndex (4,6,7),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[64,
    48,
    57,
    63,
    3,
    47,
    39],⟨areaIndex (6,7,8),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[65,
    49,
    58,
    64,
    3,
    47,
    39],⟨areaIndex (6,7,9),true,(24449/200000)⟩⟩,
    .regular ⟨.polynomial 2,[64,
    58,
    3],⟨areaIndex (0,3,7),true,(61649/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,7),true,(61649/200000)⟩,
    ⟨areaIndex (6,7,9),true,(24449/200000)⟩,
    ⟨areaIndex (6,7,8),true,(24449/200000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (3,6,7),true,(24449/200000)⟩,
    ⟨areaIndex (0,7,9),true,(308237/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(77059/250000)⟩,
    ⟨areaIndex (0,4,7),true,(308241/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 3,[61,
    59,
    3],⟨areaIndex (0,4,7),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 4,[60,
    59,
    3],⟨areaIndex (0,7,8),true,(61649/200000)⟩⟩,
    .regular ⟨.polynomial 5,[61,
    59,
    3],⟨areaIndex (0,7,9),true,(61649/200000)⟩⟩,
    .regular ⟨.polynomial 6,[3,
    48,
    65,
    50,
    49],⟨areaIndex (0,3,8),true,(97273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[71,
    55,
    64,
    70,
    4,
    57,
    52],⟨areaIndex (3,6,7),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[72,
    56,
    65,
    71,
    3,
    55,
    47],⟨areaIndex (6,7,8),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[73,
    57,
    66,
    72,
    3,
    55,
    47],⟨areaIndex (6,7,9),true,(61123/500000)⟩⟩,
    .regular ⟨.polynomial 2,[72,
    66,
    2],⟨areaIndex (0,3,7),true,(154123/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7),true,(154123/500000)⟩,
    ⟨areaIndex (6,7,9),true,(61123/500000)⟩,
    ⟨areaIndex (6,7,8),true,(61123/500000)⟩,
    ⟨areaIndex (3,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (0,3,8),true,(97273/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(61649/200000)⟩,
    ⟨areaIndex (0,7,8),true,(61649/200000)⟩,
    ⟨areaIndex (0,4,7),true,(154123/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 4,[67,
    66,
    2],⟨areaIndex (0,7,8),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 5,[68,
    66,
    2],⟨areaIndex (0,7,9),true,(154123/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,7,8),true,(154123/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def bounds : List Endpoint := state6

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage93Coordinates.final_holds S ht hg
  have hs := Context29.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed28 S ht hg hbox hs,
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

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound262 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (2,3,6),false,(321293/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound331 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound338 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound342 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,3,8),true,(97273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound343 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (3,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound344 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (6,7,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound345 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound348 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound349 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,7,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage93Areas
