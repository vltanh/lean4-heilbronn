module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage67Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage69Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 69 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage69Areas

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
local notation "facts" => Context23.facts

theorem previous67 (hg : AllHold (SFact.Holds W) Context23.given) :
    AllHold (SFact.Holds W) Context21.given := by
  have hn : Context21.given.all (Context23.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound30 S ht (previous67 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(208470807119/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (208470807119/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(19353/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound40 S ht (previous67 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound46 S ht (previous67 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(216031/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (216031/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound48 S ht (previous67 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(24772938087/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (24772938087/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound68 S ht (previous67 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(310951/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound70 S ht (previous67 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(116181/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound78 S ht (previous67 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(116181/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound90 S ht (previous67 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (19956226851/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(116181/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound114 S ht (previous67 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound168 S ht (previous67 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound204 S ht (previous67 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound206 S ht (previous67 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(5931/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound208 S ht (previous67 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage69Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage67Areas.bound230 S ht (previous67 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(61123/500000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(5931/62500)⟩,
    ⟨areaIndex (4,6,8),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(61123/500000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(116181/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩,
    ⟨areaIndex (1,3,6),true,(116181/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(116181/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,4),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(310951/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(24772938087/31250000000)⟩,
    ⟨areaIndex (0,4,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,4,7),false,(216031/250000)⟩,
    ⟨areaIndex (0,4,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(19353/62500)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(208470807119/250000000000)⟩,
    ⟨areaIndex (0,3,4),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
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

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,2,5,6)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,3,6,9)
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,6,8,9)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,2,4,6)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,3,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,4,6,7)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,3,5,6)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,5,6,7)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,5,6,8)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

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
    clause14]

def steps0 : List Step := [.regular ⟨.polynomial 0,[28,
    16,
    22],⟨areaIndex (1,2,4),true,(302181/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[26,
    14,
    23],⟨areaIndex (1,3,4),true,(331427/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[24,
    8,
    22],⟨areaIndex (1,4,7),true,(331427/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[25,
    8,
    22],⟨areaIndex (1,4,8),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 4,[35,
    16,
    2,
    21,
    28],⟨areaIndex (2,3,4),true,(19779/200000)⟩⟩,
    .regular ⟨.polynomial 5,[32,
    17,
    2,
    22,
    29],⟨areaIndex (2,4,7),true,(19779/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[55,
    21,
    43,
    54,
    53,
    1,
    20],⟨areaIndex (3,4,6),true,(123047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[56,
    22,
    44,
    55,
    48,
    1,
    14],⟨areaIndex (4,6,7),true,(123047/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,6,7),true,(123047/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(123047/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(19779/200000)⟩,
    ⟨areaIndex (2,3,4),true,(19779/200000)⟩,
    ⟨areaIndex (1,4,8),true,(154123/500000)⟩,
    ⟨areaIndex (1,4,7),true,(331427/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(331427/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(302181/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[54,
    1,
    50,
    53,
    40,
    16,
    11],⟨areaIndex (6,8,9),true,(3129/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[49,
    1,
    45,
    51,
    53,
    20,
    18],⟨areaIndex (3,6,9),true,(123849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,2,false⟩,[48,
    15,
    45,
    52,
    64,
    9,
    36],⟨areaIndex (1,2,6),true,(5877/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[49,
    16,
    46,
    53,
    64,
    9,
    34],⟨areaIndex (1,3,6),true,(120971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[50,
    17,
    47,
    54,
    63,
    9,
    30],⟨areaIndex (1,6,7),true,(120971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[43,
    29,
    35,
    2,
    65,
    63,
    56],⟨areaIndex (0,5,6),true,(118273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[43,
    29,
    35,
    3,
    12,
    9,
    28],⟨areaIndex (3,4,6),true,(126197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[44,
    30,
    36,
    4,
    12,
    9,
    22],⟨areaIndex (4,6,7),true,(126197/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,7),true,(126197/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(126197/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(118273/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(120971/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(120971/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(5877/50000)⟩,
    ⟨areaIndex (3,6,9),true,(123849/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(3129/25000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 6,[2,
    64,
    31],⟨areaIndex (0,2,5),true,(304273/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[62,
    51,
    7],⟨areaIndex (0,3,9),true,(309849/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[53,
    52,
    9],⟨areaIndex (0,8,9),true,(7779/25000)⟩⟩,
    .regular ⟨.polynomial 9,[41,
    8,
    35],⟨areaIndex (1,2,4),true,(15177/50000)⟩⟩,
    .regular ⟨.polynomial 10,[42,
    8,
    5],⟨areaIndex (1,3,4),true,(42521/125000)⟩⟩,
    .regular ⟨.polynomial 11,[43,
    8,
    5],⟨areaIndex (1,4,7),true,(42521/125000)⟩⟩,
    .regular ⟨.polynomial 4,[53,
    34,
    1,
    39,
    46],⟨areaIndex (2,3,4),true,(25233/250000)⟩⟩,
    .regular ⟨.polynomial 5,[50,
    35,
    1,
    40,
    47],⟨areaIndex (2,4,7),true,(25233/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,7),true,(25233/250000)⟩,
    ⟨areaIndex (2,3,4),true,(25233/250000)⟩,
    ⟨areaIndex (1,4,7),true,(42521/125000)⟩,
    ⟨areaIndex (1,3,4),true,(42521/125000)⟩,
    ⟨areaIndex (1,2,4),true,(15177/50000)⟩,
    ⟨areaIndex (0,8,9),true,(7779/25000)⟩,
    ⟨areaIndex (0,3,9),true,(309849/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(304273/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[70,
    9,
    66,
    69,
    5,
    32,
    27],⟨areaIndex (6,8,9),true,(25203/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[65,
    9,
    61,
    67,
    7,
    36,
    34],⟨areaIndex (3,6,9),true,(31167/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,2,false⟩,[64,
    31,
    61,
    68,
    80,
    6,
    52],⟨areaIndex (1,2,6),true,(117699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[65,
    32,
    62,
    69,
    80,
    6,
    50],⟨areaIndex (1,3,6),true,(30499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[66,
    33,
    63,
    70,
    79,
    6,
    46],⟨areaIndex (1,6,7),true,(30499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[59,
    45,
    51,
    2,
    81,
    12,
    72],⟨areaIndex (0,5,6),true,(121707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[59,
    45,
    51,
    3,
    9,
    7,
    44],⟨areaIndex (3,4,6),true,(63831/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[60,
    46,
    52,
    4,
    9,
    7,
    38],⟨areaIndex (4,6,7),true,(63831/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,7),true,(63831/500000)⟩,
    ⟨areaIndex (3,4,6),true,(63831/500000)⟩,
    ⟨areaIndex (0,5,6),true,(121707/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(30499/250000)⟩,
    ⟨areaIndex (1,3,6),true,(30499/250000)⟩,
    ⟨areaIndex (1,2,6),true,(117699/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(31167/250000)⟩,
    ⟨areaIndex (6,8,9),true,(25203/200000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 6,[2,
    80,
    47],⟨areaIndex (0,2,5),true,(307707/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[78,
    67,
    7],⟨areaIndex (0,3,9),true,(77667/250000)⟩⟩,
    .regular ⟨.polynomial 8,[69,
    68,
    9],⟨areaIndex (0,8,9),true,(62403/200000)⟩⟩,
    .regular ⟨.polynomial 9,[57,
    8,
    51],⟨areaIndex (1,2,4),true,(303699/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[58,
    8,
    5],⟨areaIndex (1,3,4),true,(171329/500000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    8,
    5],⟨areaIndex (1,4,7),true,(171329/500000)⟩⟩,
    .regular ⟨.polynomial 4,[69,
    50,
    1,
    55,
    62],⟨areaIndex (2,3,4),true,(12689/125000)⟩⟩,
    .regular ⟨.polynomial 5,[66,
    51,
    1,
    56,
    63],⟨areaIndex (2,4,7),true,(12689/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,7),true,(12689/125000)⟩,
    ⟨areaIndex (2,3,4),true,(12689/125000)⟩,
    ⟨areaIndex (1,4,7),true,(171329/500000)⟩,
    ⟨areaIndex (1,3,4),true,(171329/500000)⟩,
    ⟨areaIndex (1,2,4),true,(303699/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(62403/200000)⟩,
    ⟨areaIndex (0,3,9),true,(77667/250000)⟩,
    ⟨areaIndex (0,2,5),true,(307707/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[86,
    9,
    82,
    85,
    5,
    48,
    43],⟨areaIndex (6,8,9),true,(126529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[81,
    9,
    77,
    83,
    7,
    52,
    50],⟨areaIndex (3,6,9),true,(125157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,2,false⟩,[80,
    47,
    77,
    84,
    96,
    6,
    68],⟨areaIndex (1,2,6),true,(58859/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[81,
    48,
    78,
    85,
    96,
    6,
    66],⟨areaIndex (1,3,6),true,(7643/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[82,
    49,
    79,
    86,
    95,
    6,
    62],⟨areaIndex (1,6,7),true,(7643/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[75,
    61,
    67,
    2,
    97,
    12,
    88],⟨areaIndex (0,5,6),true,(122173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[75,
    61,
    67,
    3,
    9,
    7,
    60],⟨areaIndex (3,4,6),true,(128079/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[76,
    62,
    68,
    4,
    9,
    7,
    54],⟨areaIndex (4,6,7),true,(128079/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,7),true,(128079/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(128079/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(122173/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(7643/62500)⟩,
    ⟨areaIndex (1,3,6),true,(7643/62500)⟩,
    ⟨areaIndex (1,2,6),true,(58859/500000)⟩,
    ⟨areaIndex (3,6,9),true,(125157/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(126529/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 6,[2,
    96,
    63],⟨areaIndex (0,2,5),true,(308173/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[94,
    83,
    7],⟨areaIndex (0,3,9),true,(311157/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[85,
    84,
    9],⟨areaIndex (0,8,9),true,(312529/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[73,
    8,
    67],⟨areaIndex (1,2,4),true,(151859/500000)⟩⟩,
    .regular ⟨.polynomial 10,[74,
    8,
    5],⟨areaIndex (1,3,4),true,(343367/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[75,
    8,
    5],⟨areaIndex (1,4,7),true,(343367/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[85,
    66,
    1,
    71,
    78],⟨areaIndex (2,3,4),true,(101677/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[82,
    67,
    1,
    72,
    79],⟨areaIndex (2,4,7),true,(101677/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,7),true,(101677/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(101677/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(343367/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(343367/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(151859/500000)⟩,
    ⟨areaIndex (0,8,9),true,(312529/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(311157/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(308173/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[102,
    9,
    98,
    101,
    5,
    64,
    59],⟨areaIndex (6,8,9),true,(63359/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[97,
    9,
    93,
    99,
    7,
    68,
    66],⟨areaIndex (3,6,9),true,(62667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,2,false⟩,[96,
    63,
    93,
    100,
    112,
    6,
    84],⟨areaIndex (1,2,6),true,(2943/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[97,
    64,
    94,
    101,
    112,
    6,
    82],⟨areaIndex (1,3,6),true,(122371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[98,
    65,
    95,
    102,
    111,
    6,
    78],⟨areaIndex (1,6,7),true,(122371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[91,
    77,
    83,
    2,
    113,
    12,
    104],⟨areaIndex (0,5,6),true,(30559/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[91,
    77,
    83,
    3,
    9,
    7,
    76],⟨areaIndex (3,4,6),true,(128197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[92,
    78,
    84,
    4,
    9,
    7,
    70],⟨areaIndex (4,6,7),true,(128197/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,7),true,(128197/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(128197/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(30559/250000)⟩,
    ⟨areaIndex (1,6,7),true,(122371/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(122371/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(2943/25000)⟩,
    ⟨areaIndex (3,6,9),true,(62667/500000)⟩,
    ⟨areaIndex (6,8,9),true,(63359/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 6,[2,
    112,
    79],⟨areaIndex (0,2,5),true,(77059/250000)⟩⟩,
    .regular ⟨.polynomial 7,[110,
    99,
    7],⟨areaIndex (0,3,9),true,(155667/500000)⟩⟩,
    .regular ⟨.polynomial 8,[101,
    100,
    9],⟨areaIndex (0,8,9),true,(156359/500000)⟩⟩,
    .regular ⟨.polynomial 9,[89,
    8,
    83],⟨areaIndex (1,2,4),true,(7593/25000)⟩⟩,
    .regular ⟨.polynomial 10,[90,
    8,
    5],⟨areaIndex (1,3,4),true,(21473/62500)⟩⟩,
    .regular ⟨.polynomial 11,[91,
    8,
    5],⟨areaIndex (1,4,7),true,(21473/62500)⟩⟩,
    .regular ⟨.polynomial 4,[101,
    82,
    1,
    87,
    94],⟨areaIndex (2,3,4),true,(25431/250000)⟩⟩,
    .regular ⟨.polynomial 5,[98,
    83,
    1,
    88,
    95],⟨areaIndex (2,4,7),true,(25431/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,7),true,(25431/250000)⟩,
    ⟨areaIndex (2,3,4),true,(25431/250000)⟩,
    ⟨areaIndex (1,4,7),true,(21473/62500)⟩,
    ⟨areaIndex (1,3,4),true,(21473/62500)⟩,
    ⟨areaIndex (1,2,4),true,(7593/25000)⟩,
    ⟨areaIndex (0,8,9),true,(156359/500000)⟩,
    ⟨areaIndex (0,3,9),true,(155667/500000)⟩,
    ⟨areaIndex (0,2,5),true,(77059/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[118,
    9,
    114,
    117,
    5,
    80,
    75],⟨areaIndex (6,8,9),true,(63389/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[113,
    9,
    109,
    115,
    7,
    84,
    82],⟨areaIndex (3,6,9),true,(12539/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[112,
    79,
    109,
    116,
    127,
    5,
    97],⟨areaIndex (1,3,6),true,(24479/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[113,
    80,
    110,
    117,
    126,
    5,
    93],⟨areaIndex (1,6,7),true,(24479/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[106,
    92,
    98,
    17,
    128,
    11,
    119],⟨areaIndex (0,5,6),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[106,
    92,
    98,
    18,
    8,
    6,
    91],⟨areaIndex (3,4,6),true,(128231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[107,
    93,
    99,
    19,
    8,
    6,
    85],⟨areaIndex (4,6,7),true,(128231/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[2,
    127,
    94],⟨areaIndex (0,2,5),true,(61649/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,5),true,(61649/200000)⟩,
    ⟨areaIndex (4,6,7),true,(128231/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(128231/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(24449/200000)⟩,
    ⟨areaIndex (1,6,7),true,(24479/200000)⟩,
    ⟨areaIndex (1,3,6),true,(24479/200000)⟩,
    ⟨areaIndex (3,6,9),true,(12539/100000)⟩,
    ⟨areaIndex (6,8,9),true,(63389/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 7,[125,
    114,
    6],⟨areaIndex (0,3,9),true,(31139/100000)⟩⟩,
    .regular ⟨.polynomial 8,[116,
    115,
    8],⟨areaIndex (0,8,9),true,(156389/500000)⟩⟩,
    .regular ⟨.polynomial 10,[104,
    7,
    4],⟨areaIndex (1,3,4),true,(171813/500000)⟩⟩,
    .regular ⟨.polynomial 11,[105,
    7,
    4],⟨areaIndex (1,4,7),true,(171813/500000)⟩⟩,
    .regular ⟨.polynomial 4,[115,
    96,
    1,
    101,
    108],⟨areaIndex (2,3,4),true,(50869/500000)⟩⟩,
    .regular ⟨.polynomial 5,[112,
    97,
    1,
    102,
    109],⟨areaIndex (2,4,7),true,(50869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[132,
    8,
    128,
    131,
    4,
    94,
    89],⟨areaIndex (6,8,9),true,(31699/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[127,
    8,
    123,
    129,
    6,
    98,
    96],⟨areaIndex (3,6,9),true,(125407/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,9),true,(125407/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(31699/250000)⟩,
    ⟨areaIndex (2,4,7),true,(50869/500000)⟩,
    ⟨areaIndex (2,3,4),true,(50869/500000)⟩,
    ⟨areaIndex (1,4,7),true,(171813/500000)⟩,
    ⟨areaIndex (1,3,4),true,(171813/500000)⟩,
    ⟨areaIndex (0,8,9),true,(156389/500000)⟩,
    ⟨areaIndex (0,3,9),true,(31139/100000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[126,
    93,
    123,
    130,
    141,
    5,
    111],⟨areaIndex (1,3,6),true,(61201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[127,
    94,
    124,
    131,
    140,
    5,
    107],⟨areaIndex (1,6,7),true,(61201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[120,
    106,
    112,
    31,
    142,
    10,
    133],⟨areaIndex (0,5,6),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[120,
    106,
    112,
    32,
    8,
    6,
    105],⟨areaIndex (3,4,6),true,(128241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[121,
    107,
    113,
    33,
    8,
    6,
    99],⟨areaIndex (4,6,7),true,(128241/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[2,
    141,
    108],⟨areaIndex (0,2,5),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 12,[3,
    139,
    104],⟨areaIndex (0,3,5),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 7,[140,
    129,
    7],⟨areaIndex (0,3,9),true,(311407/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,9),true,(311407/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,5),true,(154123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(128241/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(128241/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(61123/500000)⟩,
    ⟨areaIndex (1,6,7),true,(61201/500000)⟩,
    ⟨areaIndex (1,3,6),true,(61201/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 13,[5,
    132,
    98],⟨areaIndex (0,5,7),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 14,[6,
    132,
    98],⟨areaIndex (0,5,8),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 8,[133,
    132,
    11],⟨areaIndex (0,8,9),true,(78199/250000)⟩⟩,
    .regular ⟨.polynomial 10,[121,
    10,
    7],⟨areaIndex (1,3,4),true,(343643/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[122,
    10,
    7],⟨areaIndex (1,4,7),true,(343643/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[132,
    113,
    1,
    118,
    125],⟨areaIndex (2,3,4),true,(50871/500000)⟩⟩,
    .regular ⟨.polynomial 5,[129,
    114,
    1,
    119,
    126],⟨areaIndex (2,4,7),true,(50871/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[149,
    11,
    145,
    148,
    4,
    111,
    106],⟨areaIndex (6,8,9),true,(126801/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (6,8,9),true,(126801/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(50871/500000)⟩,
    ⟨areaIndex (2,3,4),true,(50871/500000)⟩,
    ⟨areaIndex (1,4,7),true,(343643/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(343643/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(78199/250000)⟩,
    ⟨areaIndex (0,5,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,5,7),true,(154123/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[144,
    11,
    140,
    146,
    8,
    115,
    113],⟨areaIndex (3,6,9),true,(31353/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[143,
    110,
    140,
    147,
    158,
    5,
    128],⟨areaIndex (1,3,6),true,(30601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[144,
    111,
    141,
    148,
    157,
    5,
    124],⟨areaIndex (1,6,7),true,(30601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[136,
    122,
    128,
    48,
    7,
    5,
    121],⟨areaIndex (3,4,6),true,(32061/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[137,
    123,
    129,
    49,
    7,
    5,
    115],⟨areaIndex (4,6,7),true,(32061/250000)⟩⟩,
    .regular ⟨.polynomial 7,[154,
    143,
    4],⟨areaIndex (0,3,9),true,(77853/250000)⟩⟩,
    .regular ⟨.polynomial 8,[145,
    144,
    6],⟨areaIndex (0,8,9),true,(312801/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[133,
    5,
    3],⟨areaIndex (1,3,4),true,(10739/31250)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,4),true,(10739/31250)⟩,
    ⟨areaIndex (0,8,9),true,(312801/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(77853/250000)⟩,
    ⟨areaIndex (4,6,7),true,(32061/250000)⟩,
    ⟨areaIndex (3,4,6),true,(32061/250000)⟩,
    ⟨areaIndex (1,6,7),true,(30601/250000)⟩,
    ⟨areaIndex (1,3,6),true,(30601/250000)⟩,
    ⟨areaIndex (3,6,9),true,(31353/250000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 11,[134,
    5,
    3],⟨areaIndex (1,4,7),true,(10739/31250)⟩⟩,
    .regular ⟨.polynomial 4,[144,
    125,
    1,
    130,
    137],⟨areaIndex (2,3,4),true,(101743/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[141,
    126,
    1,
    131,
    138],⟨areaIndex (2,4,7),true,(101743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[161,
    7,
    157,
    160,
    4,
    123,
    118],⟨areaIndex (6,8,9),true,(126803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[156,
    7,
    152,
    158,
    6,
    127,
    125],⟨areaIndex (3,6,9),true,(62707/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[146,
    132,
    138,
    58,
    5,
    3,
    131],⟨areaIndex (3,4,6),true,(25649/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[147,
    133,
    139,
    59,
    5,
    3,
    125],⟨areaIndex (4,6,7),true,(25649/200000)⟩⟩,
    .regular ⟨.polynomial 7,[164,
    153,
    2],⟨areaIndex (0,3,9),true,(155707/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,9),true,(155707/500000)⟩,
    ⟨areaIndex (4,6,7),true,(25649/200000)⟩,
    ⟨areaIndex (3,4,6),true,(25649/200000)⟩,
    ⟨areaIndex (3,6,9),true,(62707/500000)⟩,
    ⟨areaIndex (6,8,9),true,(126803/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(101743/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(101743/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(10739/31250)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 8,[155,
    154,
    4],⟨areaIndex (0,8,9),true,(312803/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[143,
    15,
    3],⟨areaIndex (1,3,4),true,(343649/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[144,
    15,
    3],⟨areaIndex (1,4,7),true,(343649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,8,9,false⟩,[169,
    5,
    165,
    168,
    2,
    131,
    126],⟨areaIndex (6,8,9),true,(31701/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[162,
    129,
    159,
    166,
    177,
    2,
    147],⟨areaIndex (1,3,6),true,(24481/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,7,false⟩,[163,
    130,
    160,
    167,
    176,
    2,
    143],⟨areaIndex (1,6,7),true,(24481/200000)⟩⟩,
    .regular ⟨.polynomial 8,[161,
    160,
    2],⟨areaIndex (0,8,9),true,(78201/250000)⟩⟩,
    .regular ⟨.polynomial 10,[149,
    2,
    9],⟨areaIndex (1,3,4),true,(6873/20000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,3,4),true,(6873/20000)⟩,
    ⟨areaIndex (0,8,9),true,(78201/250000)⟩,
    ⟨areaIndex (1,6,7),true,(24481/200000)⟩,
    ⟨areaIndex (1,3,6),true,(24481/200000)⟩,
    ⟨areaIndex (6,8,9),true,(31701/250000)⟩,
    ⟨areaIndex (1,4,7),true,(343649/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(343649/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(312803/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 11,[150,
    2,
    9],⟨areaIndex (1,4,7),true,(6873/20000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,4,7),true,(6873/20000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def bounds : List Endpoint := state16

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage69Coordinates.final_holds S ht hg
  have hs := Context23.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed54 S ht hg hbox hs,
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

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,9),true,(5931/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound241 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound380 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,4),true,(7593/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound431 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound435 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound437 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound440 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound441 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound480 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,4,6),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound481 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,7),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound483 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,9),true,(155707/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound491 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,8,9),true,(78201/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound492 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,4),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound494 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,7),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage69Areas
