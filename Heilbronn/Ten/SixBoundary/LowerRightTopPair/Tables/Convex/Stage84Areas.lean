module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage82Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage84Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 84 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage84Areas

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
local notation "facts" => Context28.facts

theorem previous82 (hg : AllHold (SFact.Holds W) Context28.given) :
    AllHold (SFact.Holds W) Context26.given := by
  have hn : Context26.given.all (Context28.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(1439/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound28 S ht (previous82 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(216031/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (216031/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound50 S ht (previous82 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(600891499353/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,9) false false [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12])] (600891499353/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,9)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(61623/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound78 S ht (previous82 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(892377/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (892377/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(61623/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound90 S ht (previous82 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (19956226851/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(431761/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (431761/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(330907/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,9) false false [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1])] (330907/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(61623/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound114 S ht (previous82 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(61623/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound116 S ht (previous82 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound170 S ht (previous82 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(189076082099/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (189076082099/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound206 S ht (previous82 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound208 S ht (previous82 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound210 S ht (previous82 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),false,(222343/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage82Areas.bound223 S ht (previous82 hg)

def seeds : List Endpoint := [⟨areaIndex (5,6,9),false,(222343/500000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,8),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(189076082099/500000000000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(61123/500000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(61623/500000)⟩,
    ⟨areaIndex (1,6,7),true,(61623/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(330907/500000)⟩,
    ⟨areaIndex (1,4,8),false,(431761/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩,
    ⟨areaIndex (1,3,6),true,(61623/500000)⟩,
    ⟨areaIndex (1,3,4),false,(892377/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(61623/500000)⟩,
    ⟨areaIndex (1,2,5),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,9),false,(600891499353/1000000000000)⟩,
    ⟨areaIndex (0,4,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,4,7),false,(216031/250000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,9),true,(1439/12500)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),true,(93/1000)⟩,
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

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def terms8 : SignedPoly := [((-1),[(1,2,4),
    (1,4,9)]),
    ((-1023/1000),[(1,2,4)]),
    ((1023/1000),[(1,2,9)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[(1,4,7),
    (1,4,9)]),
    ((1023/1000),[(1,4,7)]),
    ((1023/1000),[(1,7,9)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((-1),[(1,3,4),
    (1,4,9)]),
    ((-1023/1000),[(1,3,4)]),
    ((1023/1000),[(1,3,9)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation11 : Relation := .affine (0,5,6,9)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,2,4,6)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,3,4,6)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,4,6,7)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,4,6,8)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,2,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,5,6,8)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,3,4,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def terms19 : SignedPoly := [((-1),[(0,3,4),
    (0,4,9)]),
    ((-1023/1000),[(0,3,4)]),
    ((1023/1000),[(0,3,9)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .affine (1,5,6,8)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,3,5,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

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
    clause21]

def steps0 : List Step := [.regular ⟨.polynomial 0,[34,
    20,
    28],⟨areaIndex (1,2,4),true,(154623/500000)⟩⟩,
    .regular ⟨.polynomial 1,[32,
    16,
    29],⟨areaIndex (1,3,4),true,(84623/250000)⟩⟩,
    .regular ⟨.polynomial 2,[30,
    8,
    26],⟨areaIndex (1,4,7),true,(84623/250000)⟩⟩,
    .regular ⟨.polynomial 3,[31,
    8,
    26],⟨areaIndex (1,4,8),true,(84623/250000)⟩⟩,
    .regular ⟨.polynomial 4,[32,
    8,
    26],⟨areaIndex (1,4,9),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 5,[41,
    19,
    3,
    26,
    35],⟨areaIndex (2,3,4),true,(100541/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[39,
    20,
    3,
    27,
    36],⟨areaIndex (2,4,7),true,(100541/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[36,
    10,
    3,
    16,
    20],⟨areaIndex (1,8,9),true,(53059/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,8,9),true,(53059/500000)⟩,
    ⟨areaIndex (2,4,7),true,(100541/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(100541/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(154123/500000)⟩,
    ⟨areaIndex (1,4,8),true,(84623/250000)⟩,
    ⟨areaIndex (1,4,7),true,(84623/250000)⟩,
    ⟨areaIndex (1,3,4),true,(84623/250000)⟩,
    ⟨areaIndex (1,2,4),true,(154623/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [7,
    34] ⟨areaIndex (1,2,9),true,(1706/15625)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [6,
    35] ⟨areaIndex (1,7,9),true,(119509/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [8,
    36] ⟨areaIndex (1,3,9),true,(119509/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[52,
    15,
    48,
    55,
    64,
    10,
    2],⟨areaIndex (1,2,6),true,(128973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[53,
    16,
    49,
    56,
    64,
    10,
    1],⟨areaIndex (1,3,6),true,(135097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[54,
    17,
    50,
    57,
    63,
    10,
    3],⟨areaIndex (1,6,7),true,(135097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[55,
    18,
    51,
    58,
    63,
    10,
    6],⟨areaIndex (1,6,8),true,(5321/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[50,
    33,
    40,
    3,
    13,
    9,
    31],⟨areaIndex (3,4,6),true,(127381/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6),true,(127381/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(5321/40000)⟩,
    ⟨areaIndex (1,6,7),true,(135097/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(135097/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128973/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(119509/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(119509/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(1706/15625)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[51,
    34,
    41,
    4,
    13,
    9,
    24],⟨areaIndex (4,6,7),true,(127381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[52,
    35,
    42,
    5,
    13,
    36,
    24],⟨areaIndex (4,6,8),true,(31589/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[44,
    22,
    40,
    46,
    69,
    63,
    58],⟨areaIndex (0,5,6),true,(119137/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    56,
    20],⟨areaIndex (0,5,9),true,(305137/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[48,
    8,
    40],⟨areaIndex (1,2,4),true,(314973/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[49,
    8,
    5],⟨areaIndex (1,3,4),true,(177739/500000)⟩⟩,
    .regular ⟨.polynomial 14,[50,
    8,
    5],⟨areaIndex (1,4,7),true,(177739/500000)⟩⟩,
    .regular ⟨.polynomial 15,[51,
    8,
    5],⟨areaIndex (1,4,8),true,(352381/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,4,8),true,(352381/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(177739/500000)⟩,
    ⟨areaIndex (1,3,4),true,(177739/500000)⟩,
    ⟨areaIndex (1,2,4),true,(314973/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(305137/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(119137/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(31589/250000)⟩,
    ⟨areaIndex (4,6,7),true,(127381/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 5,[60,
    38,
    2,
    45,
    54],⟨areaIndex (2,3,4),true,(104499/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[58,
    39,
    2,
    46,
    55],⟨areaIndex (2,4,7),true,(104499/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[55,
    29,
    2,
    35,
    39],⟨areaIndex (1,8,9),true,(109533/1000000)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    53] ⟨areaIndex (1,2,9),true,(55603/500000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    54] ⟨areaIndex (1,7,9),true,(125507/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    55] ⟨areaIndex (1,3,9),true,(125507/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[71,
    34,
    67,
    74,
    83,
    9,
    2],⟨areaIndex (1,2,6),true,(32543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[72,
    35,
    68,
    75,
    83,
    9,
    1],⟨areaIndex (1,3,6),true,(69327/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,6),true,(69327/500000)⟩,
    ⟨areaIndex (1,2,6),true,(32543/250000)⟩,
    ⟨areaIndex (1,3,9),true,(125507/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(125507/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(55603/500000)⟩,
    ⟨areaIndex (1,8,9),true,(109533/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(104499/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(104499/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[73,
    36,
    69,
    76,
    82,
    9,
    3],⟨areaIndex (1,6,7),true,(69327/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[74,
    37,
    70,
    77,
    82,
    9,
    6],⟨areaIndex (1,6,8),true,(135703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[69,
    52,
    59,
    3,
    12,
    9,
    50],⟨areaIndex (3,4,6),true,(130227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[70,
    53,
    60,
    4,
    12,
    9,
    43],⟨areaIndex (4,6,7),true,(130227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[71,
    54,
    61,
    5,
    12,
    55,
    43],⟨areaIndex (4,6,8),true,(128243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[63,
    41,
    59,
    65,
    88,
    82,
    17],⟨areaIndex (0,5,6),true,(12281/100000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    75,
    39],⟨areaIndex (0,5,9),true,(30881/100000)⟩⟩,
    .regular ⟨.polynomial 12,[67,
    8,
    59],⟨areaIndex (1,2,4),true,(79043/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,2,4),true,(79043/250000)⟩,
    ⟨areaIndex (0,5,9),true,(30881/100000)⟩,
    ⟨areaIndex (0,5,6),true,(12281/100000)⟩,
    ⟨areaIndex (4,6,8),true,(128243/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130227/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(130227/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(135703/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(69327/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 13,[68,
    8,
    5],⟨areaIndex (1,3,4),true,(361881/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[69,
    8,
    5],⟨areaIndex (1,4,7),true,(361881/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[70,
    8,
    5],⟨areaIndex (1,4,8),true,(178473/500000)⟩⟩,
    .regular ⟨.polynomial 5,[79,
    57,
    2,
    64,
    73],⟨areaIndex (2,3,4),true,(105991/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[77,
    58,
    2,
    65,
    74],⟨areaIndex (2,4,7),true,(105991/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[74,
    48,
    2,
    54,
    58],⟨areaIndex (1,8,9),true,(1729/15625)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    72] ⟨areaIndex (1,2,9),true,(111629/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    73] ⟨areaIndex (1,7,9),true,(127767/1000000)⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,9),true,(127767/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(111629/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(1729/15625)⟩,
    ⟨areaIndex (2,4,7),true,(105991/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(105991/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(178473/500000)⟩,
    ⟨areaIndex (1,4,7),true,(361881/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(361881/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    74] ⟨areaIndex (1,3,9),true,(127767/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[90,
    53,
    86,
    93,
    102,
    9,
    2],⟨areaIndex (1,2,6),true,(130423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[91,
    54,
    87,
    94,
    102,
    9,
    1],⟨areaIndex (1,3,6),true,(27999/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[92,
    55,
    88,
    95,
    101,
    9,
    3],⟨areaIndex (1,6,7),true,(27999/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[93,
    56,
    89,
    96,
    101,
    9,
    6],⟨areaIndex (1,6,8),true,(136583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[88,
    71,
    78,
    3,
    12,
    9,
    69],⟨areaIndex (3,4,6),true,(131299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[89,
    72,
    79,
    4,
    12,
    9,
    62],⟨areaIndex (4,6,7),true,(131299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[90,
    73,
    80,
    5,
    12,
    74,
    62],⟨areaIndex (4,6,8),true,(4027/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8),true,(4027/31250)⟩,
    ⟨areaIndex (4,6,7),true,(131299/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(131299/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(136583/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(27999/200000)⟩,
    ⟨areaIndex (1,3,6),true,(27999/200000)⟩,
    ⟨areaIndex (1,2,6),true,(130423/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(127767/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[82,
    60,
    78,
    84,
    107,
    101,
    17],⟨areaIndex (0,5,6),true,(61663/500000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    94,
    58],⟨areaIndex (0,5,9),true,(154663/500000)⟩⟩,
    .regular ⟨.polynomial 12,[86,
    8,
    78],⟨areaIndex (1,2,4),true,(316423/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[87,
    8,
    5],⟨areaIndex (1,3,4),true,(182147/500000)⟩⟩,
    .regular ⟨.polynomial 14,[88,
    8,
    5],⟨areaIndex (1,4,7),true,(182147/500000)⟩⟩,
    .regular ⟨.polynomial 15,[89,
    8,
    5],⟨areaIndex (1,4,8),true,(358447/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[98,
    76,
    2,
    83,
    92],⟨areaIndex (2,3,4),true,(53277/500000)⟩⟩,
    .regular ⟨.polynomial 6,[96,
    77,
    2,
    84,
    93],⟨areaIndex (2,4,7),true,(53277/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,7),true,(53277/500000)⟩,
    ⟨areaIndex (2,3,4),true,(53277/500000)⟩,
    ⟨areaIndex (1,4,8),true,(358447/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(182147/500000)⟩,
    ⟨areaIndex (1,3,4),true,(182147/500000)⟩,
    ⟨areaIndex (1,2,4),true,(316423/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(154663/500000)⟩,
    ⟨areaIndex (0,5,6),true,(61663/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 7,[93,
    67,
    2,
    73,
    77],⟨areaIndex (1,8,9),true,(4441/40000)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    91] ⟨areaIndex (1,2,9),true,(55859/500000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    92] ⟨areaIndex (1,7,9),true,(128619/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    93] ⟨areaIndex (1,3,9),true,(128619/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[109,
    72,
    105,
    112,
    121,
    9,
    2],⟨areaIndex (1,2,6),true,(32619/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[110,
    73,
    106,
    113,
    121,
    9,
    1],⟨areaIndex (1,3,6),true,(281/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[111,
    74,
    107,
    114,
    120,
    9,
    3],⟨areaIndex (1,6,7),true,(281/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[112,
    75,
    108,
    115,
    120,
    9,
    6],⟨areaIndex (1,6,8),true,(17109/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,6,8),true,(17109/125000)⟩,
    ⟨areaIndex (1,6,7),true,(281/2000)⟩,
    ⟨areaIndex (1,3,6),true,(281/2000)⟩,
    ⟨areaIndex (1,2,6),true,(32619/250000)⟩,
    ⟨areaIndex (1,3,9),true,(128619/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(128619/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(55859/500000)⟩,
    ⟨areaIndex (1,8,9),true,(4441/40000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[107,
    90,
    97,
    3,
    12,
    9,
    88],⟨areaIndex (3,4,6),true,(16463/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[108,
    91,
    98,
    4,
    12,
    9,
    81],⟨areaIndex (4,6,7),true,(16463/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[109,
    92,
    99,
    5,
    12,
    93,
    81],⟨areaIndex (4,6,8),true,(32267/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[101,
    79,
    97,
    103,
    126,
    120,
    17],⟨areaIndex (0,5,6),true,(61699/500000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    113,
    77],⟨areaIndex (0,5,9),true,(154699/500000)⟩⟩,
    .regular ⟨.polynomial 12,[105,
    8,
    97],⟨areaIndex (1,2,4),true,(79119/250000)⟩⟩,
    .regular ⟨.polynomial 13,[106,
    8,
    5],⟨areaIndex (1,3,4),true,(91301/250000)⟩⟩,
    .regular ⟨.polynomial 14,[107,
    8,
    5],⟨areaIndex (1,4,7),true,(91301/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,4,7),true,(91301/250000)⟩,
    ⟨areaIndex (1,3,4),true,(91301/250000)⟩,
    ⟨areaIndex (1,2,4),true,(79119/250000)⟩,
    ⟨areaIndex (0,5,9),true,(154699/500000)⟩,
    ⟨areaIndex (0,5,6),true,(61699/500000)⟩,
    ⟨areaIndex (4,6,8),true,(32267/250000)⟩,
    ⟨areaIndex (4,6,7),true,(16463/125000)⟩,
    ⟨areaIndex (3,4,6),true,(16463/125000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 15,[108,
    8,
    5],⟨areaIndex (1,4,8),true,(17947/50000)⟩⟩,
    .regular ⟨.polynomial 5,[117,
    95,
    2,
    102,
    111],⟨areaIndex (2,3,4),true,(53383/500000)⟩⟩,
    .regular ⟨.polynomial 6,[115,
    96,
    2,
    103,
    112],⟨areaIndex (2,4,7),true,(53383/500000)⟩⟩,
    .regular ⟨.polynomial 7,[112,
    86,
    2,
    92,
    96],⟨areaIndex (1,8,9),true,(55573/500000)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    110] ⟨areaIndex (1,2,9),true,(13967/125000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    111] ⟨areaIndex (1,7,9),true,(6447/50000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    112] ⟨areaIndex (1,3,9),true,(6447/50000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[128,
    91,
    124,
    131,
    140,
    9,
    2],⟨areaIndex (1,2,6),true,(130487/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,6),true,(130487/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(6447/50000)⟩,
    ⟨areaIndex (1,7,9),true,(6447/50000)⟩,
    ⟨areaIndex (1,2,9),true,(13967/125000)⟩,
    ⟨areaIndex (1,8,9),true,(55573/500000)⟩,
    ⟨areaIndex (2,4,7),true,(53383/500000)⟩,
    ⟨areaIndex (2,3,4),true,(53383/500000)⟩,
    ⟨areaIndex (1,4,8),true,(17947/50000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[129,
    92,
    125,
    132,
    140,
    9,
    1],⟨areaIndex (1,3,6),true,(140691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[130,
    93,
    126,
    133,
    139,
    9,
    3],⟨areaIndex (1,6,7),true,(140691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[131,
    94,
    127,
    134,
    139,
    9,
    6],⟨areaIndex (1,6,8),true,(17121/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[126,
    109,
    116,
    3,
    12,
    9,
    107],⟨areaIndex (3,4,6),true,(8241/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[127,
    110,
    117,
    4,
    12,
    9,
    100],⟨areaIndex (4,6,7),true,(8241/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[128,
    111,
    118,
    5,
    12,
    112,
    100],⟨areaIndex (4,6,8),true,(64567/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[120,
    98,
    116,
    122,
    145,
    139,
    17],⟨areaIndex (0,5,6),true,(7713/62500)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    132,
    96],⟨areaIndex (0,5,9),true,(9669/31250)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,9),true,(9669/31250)⟩,
    ⟨areaIndex (0,5,6),true,(7713/62500)⟩,
    ⟨areaIndex (4,6,8),true,(64567/500000)⟩,
    ⟨areaIndex (4,6,7),true,(8241/62500)⟩,
    ⟨areaIndex (3,4,6),true,(8241/62500)⟩,
    ⟨areaIndex (1,6,8),true,(17121/125000)⟩,
    ⟨areaIndex (1,6,7),true,(140691/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(140691/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 12,[124,
    8,
    116],⟨areaIndex (1,2,4),true,(316487/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[125,
    8,
    5],⟨areaIndex (1,3,4),true,(365547/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[126,
    8,
    5],⟨areaIndex (1,4,7),true,(365547/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[127,
    8,
    5],⟨areaIndex (1,4,8),true,(179551/500000)⟩⟩,
    .regular ⟨.polynomial 5,[136,
    114,
    2,
    121,
    130],⟨areaIndex (2,3,4),true,(53423/500000)⟩⟩,
    .regular ⟨.polynomial 6,[134,
    115,
    2,
    122,
    131],⟨areaIndex (2,4,7),true,(53423/500000)⟩⟩,
    .regular ⟨.polynomial 7,[131,
    105,
    2,
    111,
    115],⟨areaIndex (1,8,9),true,(55593/500000)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    129] ⟨areaIndex (1,2,9),true,(5587/50000)⟩]
def state12 : List Endpoint := [⟨areaIndex (1,2,9),true,(5587/50000)⟩,
    ⟨areaIndex (1,8,9),true,(55593/500000)⟩,
    ⟨areaIndex (2,4,7),true,(53423/500000)⟩,
    ⟨areaIndex (2,3,4),true,(53423/500000)⟩,
    ⟨areaIndex (1,4,8),true,(179551/500000)⟩,
    ⟨areaIndex (1,4,7),true,(365547/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(365547/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(316487/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    130] ⟨areaIndex (1,7,9),true,(64531/500000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    131] ⟨areaIndex (1,3,9),true,(64531/500000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,2,false⟩,[147,
    110,
    143,
    150,
    159,
    9,
    2],⟨areaIndex (1,2,6),true,(130489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[148,
    111,
    144,
    151,
    159,
    9,
    1],⟨areaIndex (1,3,6),true,(140763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[149,
    112,
    145,
    152,
    158,
    9,
    3],⟨areaIndex (1,6,7),true,(140763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[150,
    113,
    146,
    153,
    158,
    9,
    6],⟨areaIndex (1,6,8),true,(136999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[145,
    128,
    135,
    3,
    12,
    9,
    126],⟨areaIndex (3,4,6),true,(65957/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[146,
    129,
    136,
    4,
    12,
    9,
    119],⟨areaIndex (4,6,7),true,(65957/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,6,7),true,(65957/500000)⟩,
    ⟨areaIndex (3,4,6),true,(65957/500000)⟩,
    ⟨areaIndex (1,6,8),true,(136999/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(140763/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(140763/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(130489/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(64531/500000)⟩,
    ⟨areaIndex (1,7,9),true,(64531/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[147,
    130,
    137,
    5,
    12,
    131,
    119],⟨areaIndex (4,6,8),true,(129157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,0,5,true⟩,[139,
    117,
    135,
    141,
    164,
    158,
    17],⟨areaIndex (0,5,6),true,(12341/100000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    162,
    132],⟨areaIndex (0,2,5),true,(30941/100000)⟩⟩,
    .regular ⟨.polynomial 17,[1,
    153,
    117],⟨areaIndex (0,5,8),true,(30941/100000)⟩⟩,
    .regular ⟨.polynomial 11,[2,
    153,
    117],⟨areaIndex (0,5,9),true,(30941/100000)⟩⟩,
    .regular ⟨.polynomial 12,[145,
    10,
    137],⟨areaIndex (1,2,4),true,(316489/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[146,
    10,
    7],⟨areaIndex (1,3,4),true,(365677/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[147,
    10,
    7],⟨areaIndex (1,4,7),true,(365677/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,4,7),true,(365677/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(365677/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(316489/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(30941/100000)⟩,
    ⟨areaIndex (0,5,8),true,(30941/100000)⟩,
    ⟨areaIndex (0,2,5),true,(30941/100000)⟩,
    ⟨areaIndex (0,5,6),true,(12341/100000)⟩,
    ⟨areaIndex (4,6,8),true,(129157/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 15,[148,
    10,
    7],⟨areaIndex (1,4,8),true,(89789/250000)⟩⟩,
    .regular ⟨.polynomial 5,[157,
    135,
    2,
    142,
    151],⟨areaIndex (2,3,4),true,(26719/250000)⟩⟩,
    .regular ⟨.polynomial 6,[155,
    136,
    2,
    143,
    152],⟨areaIndex (2,4,7),true,(26719/250000)⟩⟩,
    .regular ⟨.polynomial 7,[152,
    126,
    2,
    132,
    136],⟨areaIndex (1,8,9),true,(111199/1000000)⟩⟩,
    .support 8 ⟨areaIndex (1,2,4),areaIndex (1,4,9),areaIndex (1,2,9),(1023/1000)⟩ [6,
    150] ⟨areaIndex (1,2,9),true,(111741/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [5,
    151] ⟨areaIndex (1,7,9),true,(129107/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [7,
    152] ⟨areaIndex (1,3,9),true,(129107/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[168,
    131,
    164,
    171,
    179,
    8,
    0],⟨areaIndex (1,3,6),true,(14079/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,3,6),true,(14079/100000)⟩,
    ⟨areaIndex (1,3,9),true,(129107/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(129107/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(111741/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(111199/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(26719/250000)⟩,
    ⟨areaIndex (2,3,4),true,(26719/250000)⟩,
    ⟨areaIndex (1,4,8),true,(89789/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[169,
    132,
    165,
    172,
    178,
    8,
    2],⟨areaIndex (1,6,7),true,(14079/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[170,
    133,
    166,
    173,
    178,
    8,
    5],⟨areaIndex (1,6,8),true,(137009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[165,
    148,
    155,
    23,
    11,
    8,
    146],⟨areaIndex (3,4,6),true,(26387/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[166,
    149,
    156,
    24,
    11,
    8,
    139],⟨areaIndex (4,6,7),true,(26387/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[167,
    150,
    157,
    25,
    11,
    151,
    139],⟨areaIndex (4,6,8),true,(32291/250000)⟩⟩,
    .regular ⟨.polynomial 13,[161,
    5,
    2],⟨areaIndex (1,3,4),true,(14629/40000)⟩⟩,
    .regular ⟨.polynomial 14,[162,
    5,
    2],⟨areaIndex (1,4,7),true,(14629/40000)⟩⟩,
    .regular ⟨.polynomial 15,[163,
    5,
    2],⟨areaIndex (1,4,8),true,(359173/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,4,8),true,(359173/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(14629/40000)⟩,
    ⟨areaIndex (1,3,4),true,(14629/40000)⟩,
    ⟨areaIndex (4,6,8),true,(32291/250000)⟩,
    ⟨areaIndex (4,6,7),true,(26387/200000)⟩,
    ⟨areaIndex (3,4,6),true,(26387/200000)⟩,
    ⟨areaIndex (1,6,8),true,(137009/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(14079/100000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 5,[172,
    150,
    2,
    157,
    166],⟨areaIndex (2,3,4),true,(106887/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[170,
    151,
    2,
    158,
    167],⟨areaIndex (2,4,7),true,(106887/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[167,
    141,
    2,
    147,
    151],⟨areaIndex (1,8,9),true,(27801/250000)⟩⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (1,4,9),areaIndex (1,7,9),(1023/1000)⟩ [4,
    165] ⟨areaIndex (1,7,9),true,(32281/250000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [6,
    166] ⟨areaIndex (1,3,9),true,(32281/250000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[182,
    145,
    178,
    185,
    193,
    7,
    0],⟨areaIndex (1,3,6),true,(88/625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,7,false⟩,[183,
    146,
    179,
    186,
    192,
    7,
    2],⟨areaIndex (1,6,7),true,(88/625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[184,
    147,
    180,
    187,
    192,
    7,
    4],⟨areaIndex (1,6,8),true,(137013/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,6,8),true,(137013/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(88/625)⟩,
    ⟨areaIndex (1,3,6),true,(88/625)⟩,
    ⟨areaIndex (1,3,9),true,(32281/250000)⟩,
    ⟨areaIndex (1,7,9),true,(32281/250000)⟩,
    ⟨areaIndex (1,8,9),true,(27801/250000)⟩,
    ⟨areaIndex (2,4,7),true,(106887/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(106887/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[179,
    162,
    169,
    37,
    10,
    7,
    160],⟨areaIndex (3,4,6),true,(131943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[180,
    163,
    170,
    38,
    10,
    7,
    153],⟨areaIndex (4,6,7),true,(131943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[181,
    164,
    171,
    39,
    10,
    165,
    153],⟨areaIndex (4,6,8),true,(64583/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,4),6,8,9,false⟩,[179,
    2,
    175,
    5,
    8,
    156,
    150],⟨areaIndex (6,8,9),true,(95691/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[192,
    194,
    3],⟨areaIndex (0,3,4),true,(317943/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[177,
    7,
    4],⟨areaIndex (1,3,4),true,(365743/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[178,
    7,
    4],⟨areaIndex (1,4,7),true,(365743/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[179,
    7,
    4],⟨areaIndex (1,4,8),true,(359179/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,4,8),true,(359179/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(365743/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(365743/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(317943/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(95691/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(64583/500000)⟩,
    ⟨areaIndex (4,6,7),true,(131943/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(131943/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 5,[188,
    166,
    2,
    173,
    182],⟨areaIndex (2,3,4),true,(106891/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[186,
    167,
    2,
    174,
    183],⟨areaIndex (2,4,7),true,(106891/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[183,
    157,
    2,
    163,
    167],⟨areaIndex (1,8,9),true,(22241/200000)⟩⟩,
    .support 19 ⟨areaIndex (0,3,4),areaIndex (0,4,9),areaIndex (0,3,9),(1023/1000)⟩ [6,
    196] ⟨areaIndex (0,3,9),true,(131189/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [6,
    182] ⟨areaIndex (1,3,9),true,(129131/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[200,
    11,
    196,
    201,
    1,
    169,
    167],⟨areaIndex (3,6,9),true,(98831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[199,
    162,
    195,
    202,
    210,
    8,
    1],⟨areaIndex (1,3,6),true,(35201/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,8,false⟩,[200,
    163,
    196,
    203,
    208,
    7,
    4],⟨areaIndex (1,6,8),true,(68507/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,8),true,(68507/500000)⟩,
    ⟨areaIndex (1,3,6),true,(35201/250000)⟩,
    ⟨areaIndex (3,6,9),true,(98831/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(129131/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(131189/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(22241/200000)⟩,
    ⟨areaIndex (2,4,7),true,(106891/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(106891/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[195,
    178,
    185,
    53,
    10,
    7,
    176],⟨areaIndex (3,4,6),true,(65973/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[196,
    179,
    186,
    54,
    9,
    180,
    168],⟨areaIndex (4,6,8),true,(129167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,2,7,false⟩,[189,
    0,
    2,
    190,
    195,
    8,
    179],⟨areaIndex (2,6,7),true,(23801/250000)⟩⟩,
    .regular ⟨.polynomial 13,[191,
    4,
    2],⟨areaIndex (1,3,4),true,(1463/4000)⟩⟩,
    .regular ⟨.polynomial 15,[192,
    4,
    2],⟨areaIndex (1,4,8),true,(359181/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[190,
    5,
    167],⟨areaIndex (1,5,8),true,(161507/500000)⟩⟩,
    .regular ⟨.polynomial 5,[202,
    180,
    2,
    187,
    196],⟨areaIndex (2,3,4),true,(106893/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[196,
    170,
    2,
    176,
    180],⟨areaIndex (1,8,9),true,(55603/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,8,9),true,(55603/500000)⟩,
    ⟨areaIndex (2,3,4),true,(106893/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(161507/500000)⟩,
    ⟨areaIndex (1,4,8),true,(359181/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(1463/4000)⟩,
    ⟨areaIndex (2,6,7),true,(23801/250000)⟩,
    ⟨areaIndex (4,6,8),true,(129167/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(65973/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [4,
    194] ⟨areaIndex (1,3,9),true,(129133/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[210,
    173,
    206,
    213,
    221,
    5,
    0],⟨areaIndex (1,3,6),true,(28161/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[205,
    188,
    195,
    63,
    6,
    3,
    186],⟨areaIndex (3,4,6),true,(32987/250000)⟩⟩,
    .regular ⟨.polynomial 18,[215,
    217,
    0],⟨areaIndex (0,3,4),true,(79487/250000)⟩⟩,
    .regular ⟨.polynomial 13,[200,
    2,
    1],⟨areaIndex (1,3,4),true,(365753/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,3,4),areaIndex (0,4,9),areaIndex (0,3,9),(1023/1000)⟩ [1,
    214] ⟨areaIndex (0,3,9),true,(131191/1000000)⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [1,
    200] ⟨areaIndex (1,3,9),true,(64567/500000)⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,1,3,false⟩,[216,
    179,
    212,
    219,
    227,
    2,
    0],⟨areaIndex (1,3,6),true,(70403/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,3,6),true,(70403/500000)⟩,
    ⟨areaIndex (1,3,9),true,(64567/500000)⟩,
    ⟨areaIndex (0,3,9),true,(131191/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(365753/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(79487/250000)⟩,
    ⟨areaIndex (3,4,6),true,(32987/250000)⟩,
    ⟨areaIndex (1,3,6),true,(28161/200000)⟩,
    ⟨areaIndex (1,3,9),true,(129133/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 13,[204,
    0,
    5],⟨areaIndex (1,3,4),true,(182877/500000)⟩⟩,
    .regular ⟨.polynomial 21,[202,
    1,
    188],⟨areaIndex (1,3,5),true,(163403/500000)⟩⟩,
    .support 10 ⟨areaIndex (1,3,4),areaIndex (1,4,9),areaIndex (1,3,9),(1023/1000)⟩ [1,
    204] ⟨areaIndex (1,3,9),true,(25827/200000)⟩]
def state22 : List Endpoint := [⟨areaIndex (1,3,9),true,(25827/200000)⟩,
    ⟨areaIndex (1,3,5),true,(163403/500000)⟩,
    ⟨areaIndex (1,3,4),true,(182877/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def bounds : List Endpoint := state22

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage84Coordinates.final_holds S ht hg
  have hs := Context28.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed53 S ht hg hbox hs,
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
  exact h23

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,2,9),true,(1439/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound212 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (4,6,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound225 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (5,6,9),false,(222343/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound244 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound489 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,6),true,(12341/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound490 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,2,5),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound496 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,8),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound497 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,9),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound514 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,2,9),true,(111741/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound555 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (6,8,9),true,(95691/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound577 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (3,6,9),true,(98831/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound580 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,6,8),true,(68507/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound583 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (4,6,8),true,(129167/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound585 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (2,6,7),true,(23801/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound594 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,5,8),true,(161507/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound600 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,8,9),true,(55603/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound610 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,3,4),true,(79487/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound619 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,3,9),true,(131191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound622 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,6),true,(70403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound624 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,4),true,(182877/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound625 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,5),true,(163403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound629 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,9),true,(25827/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage84Areas
