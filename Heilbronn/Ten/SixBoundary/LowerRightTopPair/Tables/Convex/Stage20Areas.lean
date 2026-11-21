module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage19Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 20 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Areas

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
local notation "facts" => Context8.facts

theorem previous19 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(7679021/15625000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (7679021/15625000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(224740397449/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (224740397449/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(54669494603/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (54669494603/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(2533/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage19Areas.bound24 S ht (previous19 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(401299436849/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (401299436849/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(365487/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (365487/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(2394/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage19Areas.bound66 S ht (previous19 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(118399/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage19Areas.bound72 S ht (previous19 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(18744206679/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (18744206679/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(159036916719/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (159036916719/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(33263/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage19Areas.bound94 S ht (previous19 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(532847924503/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (532847924503/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(77813/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage19Areas.bound122 S ht (previous19 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(156186118119/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (156186118119/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(357314882061/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (357314882061/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage20Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),false,(357314882061/1000000000000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),false,(156186118119/1000000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(77813/250000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),false,(532847924503/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(33263/100000)⟩,
    ⟨areaIndex (1,3,7),false,(159036916719/500000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,8),true,(279/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(18744206679/31250000000)⟩,
    ⟨areaIndex (1,2,3),true,(118399/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(2394/15625)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),false,(365487/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),false,(401299436849/1000000000000)⟩,
    ⟨areaIndex (0,2,7),true,(2533/8000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),false,(54669494603/100000000000)⟩,
    ⟨areaIndex (0,1,7),false,(224740397449/500000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(7679021/15625000)⟩]

def relation0 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def terms2 : SignedPoly := [((-1),[(2,3,7)]),
    ((1),[(0,2,3)]),
    ((-279/625),[])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (2,7,3,0)) (ps := [6]) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms3 : SignedPoly := [((1),[(1,3,8),
    (0,1,3)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(0,3,8)])]
def clause3 : Clause := [(terms3.index facts).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms4 : SignedPoly := [((1),[(1,7,8),
    (0,1,7)]),
    ((-1023/1000),[(1,7,8)]),
    ((1023/1000),[(0,7,8)])]
def clause4 : Clause := [(terms4.index facts).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 8) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms5 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause5 : Clause := [(terms5.index facts).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation6 : Relation := .affine (0,2,6,7)
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,2,6,8)
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (1,3,6,8)
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,6,7,8)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨2,0,3,7,8⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,2,3,7)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨0,2,3,6,7⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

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
    clause12]

def steps0 : List Step := [.regular ⟨.polynomial 0,[26,
    1,
    20,
    6,
    2],⟨areaIndex (0,3,7),true,(122287/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[27,
    2,
    21,
    7,
    23],⟨areaIndex (2,7,8),true,(119553/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[21,
    3,
    14,
    8,
    15],⟨areaIndex (2,3,8),true,(65937/500000)⟩⟩,
    .regular ⟨.polynomial 2,[8],⟨areaIndex (0,2,3),true,(290213/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [16,
    35] ⟨areaIndex (0,3,8),true,(172831/1000000)⟩,
    .support 4 ⟨areaIndex (1,7,8),areaIndex (0,1,7),areaIndex (0,7,8),(1023/1000)⟩ [12,
    34] ⟨areaIndex (0,7,8),true,(34899/200000)⟩,
    .support 5 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [21,
    17] ⟨areaIndex (1,2,3),true,(133677/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[38,
    21,
    30,
    37,
    33,
    23,
    13],⟨areaIndex (2,6,7),true,(135317/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,7),true,(135317/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(133677/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(34899/200000)⟩,
    ⟨areaIndex (0,3,8),true,(172831/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(290213/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(65937/500000)⟩,
    ⟨areaIndex (2,7,8),true,(119553/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(122287/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[37,
    17,
    29,
    38,
    3,
    20,
    9],⟨areaIndex (3,6,8),true,(79549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,7),6,0,3,true⟩,[34,
    1,
    30,
    36,
    5,
    8],⟨areaIndex (0,3,6),true,(19119/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,7),6,0,8,true⟩,[35,
    2,
    31,
    37,
    34,
    4],⟨areaIndex (0,6,8),true,(13137/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[29,
    15,
    21,
    28,
    18,
    9,
    11],⟨areaIndex (6,7,8),true,(32739/250000)⟩⟩,
    .regular ⟨.polynomial 6,[39,
    33,
    4],⟨areaIndex (0,2,7),true,(321317/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[40,
    2,
    16],⟨areaIndex (0,2,8),true,(36387/125000)⟩⟩,
    .regular ⟨.polynomial 8,[28,
    22,
    5],⟨areaIndex (1,3,8),true,(172549/500000)⟩⟩,
    .regular ⟨.polynomial 9,[24,
    23,
    3],⟨areaIndex (1,7,8),true,(79239/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,7,8),true,(79239/250000)⟩,
    ⟨areaIndex (1,3,8),true,(172549/500000)⟩,
    ⟨areaIndex (0,2,8),true,(36387/125000)⟩,
    ⟨areaIndex (0,2,7),true,(321317/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(32739/250000)⟩,
    ⟨areaIndex (0,6,8),true,(13137/125000)⟩,
    ⟨areaIndex (0,3,6),true,(19119/200000)⟩,
    ⟨areaIndex (3,6,8),true,(79549/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 10,[3,
    13,
    2,
    22,
    44],⟨areaIndex (2,7,8),true,(127027/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[4,
    18,
    11,
    23,
    19],⟨areaIndex (0,3,7),true,(129047/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[11,
    19,
    3,
    24,
    31],⟨areaIndex (2,3,8),true,(69993/500000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [4,
    50] ⟨areaIndex (0,3,8),true,(17931/100000)⟩,
    .support 4 ⟨areaIndex (1,7,8),areaIndex (0,1,7),areaIndex (0,7,8),(1023/1000)⟩ [4,
    49] ⟨areaIndex (0,7,8),true,(177693/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[52,
    35,
    11,
    51,
    8,
    37,
    27],⟨areaIndex (2,6,7),true,(27241/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[51,
    31,
    43,
    52,
    2,
    7,
    23],⟨areaIndex (3,6,8),true,(81509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,7),6,0,8,true⟩,[48,
    1,
    44,
    50,
    9,
    2],⟨areaIndex (0,6,8),true,(679/6250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,8),true,(679/6250)⟩,
    ⟨areaIndex (3,6,8),true,(81509/500000)⟩,
    ⟨areaIndex (2,6,7),true,(27241/200000)⟩,
    ⟨areaIndex (0,7,8),true,(177693/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(17931/100000)⟩,
    ⟨areaIndex (2,3,8),true,(69993/500000)⟩,
    ⟨areaIndex (0,3,7),true,(129047/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(127027/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[42,
    28,
    34,
    41,
    8,
    7,
    24],⟨areaIndex (6,7,8),true,(132999/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    12,
    30],⟨areaIndex (0,2,3),true,(294177/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[53,
    47,
    4],⟨areaIndex (0,2,7),true,(64441/200000)⟩⟩,
    .regular ⟨.polynomial 7,[54,
    3,
    30],⟨areaIndex (0,2,8),true,(3683/12500)⟩⟩,
    .regular ⟨.polynomial 8,[42,
    36,
    5],⟨areaIndex (1,3,8),true,(174509/500000)⟩⟩,
    .regular ⟨.polynomial 9,[38,
    37,
    4],⟨areaIndex (1,7,8),true,(318999/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[4,
    51,
    57,
    12,
    55],⟨areaIndex (0,3,6),true,(613/6250)⟩⟩,
    .regular ⟨.polynomial 10,[4,
    12,
    3,
    37,
    59],⟨areaIndex (2,7,8),true,(1061/8000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,8),true,(1061/8000)⟩,
    ⟨areaIndex (0,3,6),true,(613/6250)⟩,
    ⟨areaIndex (1,7,8),true,(318999/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(174509/500000)⟩,
    ⟨areaIndex (0,2,8),true,(3683/12500)⟩,
    ⟨areaIndex (0,2,7),true,(64441/200000)⟩,
    ⟨areaIndex (0,2,3),true,(294177/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(132999/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 0,[5,
    33,
    11,
    38,
    34],⟨areaIndex (0,3,7),true,(13011/100000)⟩⟩,
    .regular ⟨.polynomial 1,[26,
    34,
    4,
    39,
    46],⟨areaIndex (2,3,8),true,(35283/250000)⟩⟩,
    .support 4 ⟨areaIndex (1,7,8),areaIndex (0,1,7),areaIndex (0,7,8),(1023/1000)⟩ [4,
    63] ⟨areaIndex (0,7,8),true,(89419/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[66,
    49,
    4,
    65,
    8,
    51,
    41],⟨areaIndex (2,6,7),true,(136373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,7),6,0,8,true⟩,[61,
    0,
    57,
    63,
    8,
    1],⟨areaIndex (0,6,8),true,(109727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[55,
    41,
    47,
    54,
    7,
    5,
    37],⟨areaIndex (6,7,8),true,(16773/125000)⟩⟩,
    .regular ⟨.polynomial 11,[5,
    11,
    43],⟨areaIndex (0,2,3),true,(4627/15625)⟩⟩,
    .regular ⟨.polynomial 6,[66,
    60,
    3],⟨areaIndex (0,2,7),true,(322373/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,7),true,(322373/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(4627/15625)⟩,
    ⟨areaIndex (6,7,8),true,(16773/125000)⟩,
    ⟨areaIndex (0,6,8),true,(109727/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(136373/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(89419/500000)⟩,
    ⟨areaIndex (2,3,8),true,(35283/250000)⟩,
    ⟨areaIndex (0,3,7),true,(13011/100000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 7,[67,
    3,
    43],⟨areaIndex (0,2,8),true,(295727/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[50,
    49,
    3],⟨areaIndex (1,7,8),true,(40023/125000)⟩⟩,
    .regular ⟨.polynomial 12,[3,
    63,
    69,
    9,
    67],⟨areaIndex (0,3,6),true,(98779/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[3,
    9,
    2,
    49,
    71],⟨areaIndex (2,7,8),true,(133529/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[4,
    45,
    9,
    50,
    46],⟨areaIndex (0,3,7),true,(32613/250000)⟩⟩,
    .support 4 ⟨areaIndex (1,7,8),areaIndex (0,1,7),areaIndex (0,7,8),(1023/1000)⟩ [3,
    74] ⟨areaIndex (0,7,8),true,(179503/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[77,
    60,
    3,
    76,
    6,
    62,
    52],⟨areaIndex (2,6,7),true,(34101/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[65,
    51,
    57,
    64,
    5,
    3,
    47],⟨areaIndex (6,7,8),true,(33627/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (6,7,8),true,(33627/250000)⟩,
    ⟨areaIndex (2,6,7),true,(34101/250000)⟩,
    ⟨areaIndex (0,7,8),true,(179503/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(32613/250000)⟩,
    ⟨areaIndex (2,7,8),true,(133529/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(98779/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(40023/125000)⟩,
    ⟨areaIndex (0,2,8),true,(295727/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 11,[3,
    8,
    53],⟨areaIndex (0,2,3),true,(148319/500000)⟩⟩,
    .regular ⟨.polynomial 6,[76,
    70,
    2],⟨areaIndex (0,2,7),true,(80601/250000)⟩⟩,
    .regular ⟨.polynomial 9,[59,
    58,
    2],⟨areaIndex (1,7,8),true,(80127/250000)⟩⟩,
    .regular ⟨.polynomial 12,[2,
    72,
    78,
    6,
    76],⟨areaIndex (0,3,6),true,(3093/31250)⟩⟩,
    .regular ⟨.polynomial 0,[2,
    53,
    6,
    58,
    54],⟨areaIndex (0,3,7),true,(130633/1000000)⟩⟩,
    .support 4 ⟨areaIndex (1,7,8),areaIndex (0,1,7),areaIndex (0,7,8),(1023/1000)⟩ [2,
    82] ⟨areaIndex (0,7,8),true,(44921/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[85,
    68,
    2,
    84,
    4,
    70,
    60],⟨areaIndex (2,6,7),true,(13641/100000)⟩⟩,
    .regular ⟨.polynomial 11,[2,
    5,
    60],⟨areaIndex (0,2,3),true,(5937/20000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,3),true,(5937/20000)⟩,
    ⟨areaIndex (2,6,7),true,(13641/100000)⟩,
    ⟨areaIndex (0,7,8),true,(44921/250000)⟩,
    ⟨areaIndex (0,3,7),true,(130633/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(3093/31250)⟩,
    ⟨areaIndex (1,7,8),true,(80127/250000)⟩,
    ⟨areaIndex (0,2,7),true,(80601/250000)⟩,
    ⟨areaIndex (0,2,3),true,(148319/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 6,[83,
    77,
    1],⟨areaIndex (0,2,7),true,(32241/100000)⟩⟩,
    .regular ⟨.polynomial 12,[1,
    78,
    84,
    4,
    82],⟨areaIndex (0,3,6),true,(99067/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[1,
    59,
    4,
    64,
    60],⟨areaIndex (0,3,7),true,(65341/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[90,
    73,
    1,
    89,
    2,
    75,
    65],⟨areaIndex (2,6,7),true,(136411/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[1,
    3,
    65],⟨areaIndex (0,2,3),true,(59381/200000)⟩⟩,
    .regular ⟨.polynomial 6,[88,
    82,
    1],⟨areaIndex (0,2,7),true,(322411/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[1,
    83,
    89,
    3,
    87],⟨areaIndex (0,3,6),true,(24773/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[94,
    77,
    0,
    93,
    1,
    79,
    69],⟨areaIndex (2,6,7),true,(34103/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,7),true,(34103/250000)⟩,
    ⟨areaIndex (0,3,6),true,(24773/250000)⟩,
    ⟨areaIndex (0,2,7),true,(322411/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(59381/200000)⟩,
    ⟨areaIndex (2,6,7),true,(136411/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(65341/500000)⟩,
    ⟨areaIndex (0,3,6),true,(99067/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(32241/100000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 6,[91,
    85,
    0],⟨areaIndex (0,2,7),true,(80603/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,7),true,(80603/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def bounds : List Endpoint := state8

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage20Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed31 S ht hg hbox hs,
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
  exact h9

theorem bound806 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,7),true,(80603/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Areas
