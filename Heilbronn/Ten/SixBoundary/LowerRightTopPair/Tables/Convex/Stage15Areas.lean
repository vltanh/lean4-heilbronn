module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage14Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage15Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 15 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage15Areas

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

theorem previous14 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context7.given := by
  have hn : Context7.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(554693951939/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (554693951939/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(1305200077/2500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (1305200077/2500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(284877158311/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (284877158311/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage14Areas.bound24 S ht (previous14 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(333667/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (333667/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(2407232303/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (2407232303/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(235547879/400000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (235547879/400000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage15Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(94601/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage14Areas.bound228 S ht (previous14 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),true,(94601/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),false,(235547879/400000000)⟩,
    ⟨areaIndex (1,3,8),true,(279/1000)⟩,
    ⟨areaIndex (1,3,7),false,(2407232303/6250000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,8),true,(279/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,4),false,(333667/500000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(314727/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),false,(284877158311/500000000000)⟩,
    ⟨areaIndex (0,1,7),false,(1305200077/2500000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(554693951939/1000000000000)⟩]

def relation0 : Relation := .fan (1,7,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,3,7,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def terms2 : SignedPoly := [((1),[(1,3,8),
    (0,1,3)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(0,3,8)])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms3 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause3 : Clause := [(terms3.index facts).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation4 : Relation := .affine (0,2,6,7)
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,3,6,8)
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,6,7,8)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7]

def steps0 : List Step := [.regular ⟨.polynomial 0,[7,
    0,
    6],⟨areaIndex (1,7,8),true,(280601/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[21,
    5,
    20,
    6,
    23],⟨areaIndex (2,7,8),true,(96913/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [12,
    27] ⟨areaIndex (0,3,8),true,(127719/1000000)⟩,
    .support 3 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [16,
    12] ⟨areaIndex (1,2,3),true,(118399/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[29,
    16,
    22,
    28,
    24,
    18,
    9],⟨areaIndex (2,6,7),true,(65087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[28,
    12,
    22,
    29,
    2,
    15,
    7],⟨areaIndex (3,6,8),true,(132317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[22,
    9,
    14,
    21,
    5,
    4,
    7],⟨areaIndex (6,7,8),true,(119689/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[28,
    24,
    2],⟨areaIndex (0,2,7),true,(158087/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,7),true,(158087/500000)⟩,
    ⟨areaIndex (6,7,8),true,(119689/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(132317/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(65087/500000)⟩,
    ⟨areaIndex (1,2,3),true,(118399/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(127719/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(96913/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(280601/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 5,[20,
    14,
    2],⟨areaIndex (1,3,8),true,(318317/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    15,
    2],⟨areaIndex (1,7,8),true,(305689/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    14,
    29,
    15,
    32],⟨areaIndex (2,7,8),true,(97149/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[7,
    13,
    2,
    16,
    22],⟨areaIndex (2,3,8),true,(105449/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    37] ⟨areaIndex (0,3,8),true,(72859/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[38,
    25,
    31,
    37,
    5,
    27,
    18],⟨areaIndex (2,6,7),true,(130417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[37,
    21,
    31,
    38,
    1,
    5,
    16],⟨areaIndex (3,6,8),true,(142527/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[31,
    18,
    23,
    30,
    5,
    4,
    16],⟨areaIndex (6,7,8),true,(61609/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (6,7,8),true,(61609/500000)⟩,
    ⟨areaIndex (3,6,8),true,(142527/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(130417/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(72859/500000)⟩,
    ⟨areaIndex (2,3,8),true,(105449/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97149/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(305689/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(318317/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 4,[37,
    33,
    2],⟨areaIndex (0,2,7),true,(316417/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[29,
    23,
    2],⟨areaIndex (1,3,8),true,(328527/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[25,
    24,
    2],⟨areaIndex (1,7,8),true,(154609/500000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    7,
    38,
    24,
    41],⟨areaIndex (2,7,8),true,(52051/500000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    22,
    2,
    25,
    31],⟨areaIndex (2,3,8),true,(53957/500000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    46] ⟨areaIndex (0,3,8),true,(18799/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[47,
    34,
    40,
    46,
    5,
    36,
    27],⟨areaIndex (2,6,7),true,(65229/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[46,
    30,
    40,
    47,
    1,
    5,
    25],⟨areaIndex (3,6,8),true,(72589/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,8),true,(72589/500000)⟩,
    ⟨areaIndex (2,6,7),true,(65229/500000)⟩,
    ⟨areaIndex (0,3,8),true,(18799/125000)⟩,
    ⟨areaIndex (2,3,8),true,(53957/500000)⟩,
    ⟨areaIndex (2,7,8),true,(52051/500000)⟩,
    ⟨areaIndex (1,7,8),true,(154609/500000)⟩,
    ⟨areaIndex (1,3,8),true,(328527/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(316417/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[40,
    27,
    32,
    39,
    5,
    4,
    25],⟨areaIndex (6,7,8),true,(124679/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[46,
    42,
    2],⟨areaIndex (0,2,7),true,(158229/500000)⟩⟩,
    .regular ⟨.polynomial 5,[38,
    32,
    2],⟨areaIndex (1,3,8),true,(165589/500000)⟩⟩,
    .regular ⟨.polynomial 6,[34,
    33,
    2],⟨areaIndex (1,7,8),true,(310679/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    7,
    47,
    33,
    50],⟨areaIndex (2,7,8),true,(105479/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[25,
    31,
    2,
    34,
    40],⟨areaIndex (2,3,8),true,(54277/500000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    55] ⟨areaIndex (0,3,8),true,(30321/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[56,
    43,
    49,
    55,
    5,
    45,
    36],⟨areaIndex (2,6,7),true,(4077/31250)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,6,7),true,(4077/31250)⟩,
    ⟨areaIndex (0,3,8),true,(30321/200000)⟩,
    ⟨areaIndex (2,3,8),true,(54277/500000)⟩,
    ⟨areaIndex (2,7,8),true,(105479/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(310679/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(165589/500000)⟩,
    ⟨areaIndex (0,2,7),true,(158229/500000)⟩,
    ⟨areaIndex (6,7,8),true,(124679/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[55,
    39,
    49,
    56,
    1,
    5,
    34],⟨areaIndex (3,6,8),true,(145867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[49,
    36,
    41,
    48,
    5,
    4,
    34],⟨areaIndex (6,7,8),true,(62537/500000)⟩⟩,
    .regular ⟨.polynomial 4,[55,
    51,
    2],⟨areaIndex (0,2,7),true,(19779/62500)⟩⟩,
    .regular ⟨.polynomial 5,[47,
    41,
    2],⟨areaIndex (1,3,8),true,(331867/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[43,
    42,
    2],⟨areaIndex (1,7,8),true,(155537/500000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    7,
    56,
    42,
    59],⟨areaIndex (2,7,8),true,(21167/200000)⟩⟩,
    .regular ⟨.polynomial 7,[34,
    40,
    2,
    43,
    49],⟨areaIndex (2,3,8),true,(108721/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    64] ⟨areaIndex (0,3,8),true,(151921/1000000)⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,8),true,(151921/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(108721/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(21167/200000)⟩,
    ⟨areaIndex (1,7,8),true,(155537/500000)⟩,
    ⟨areaIndex (1,3,8),true,(331867/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(19779/62500)⟩,
    ⟨areaIndex (6,7,8),true,(62537/500000)⟩,
    ⟨areaIndex (3,6,8),true,(145867/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[65,
    52,
    58,
    64,
    5,
    54,
    45],⟨areaIndex (2,6,7),true,(26093/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[64,
    48,
    58,
    65,
    1,
    5,
    43],⟨areaIndex (3,6,8),true,(73023/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[58,
    45,
    50,
    57,
    5,
    4,
    43],⟨areaIndex (6,7,8),true,(125179/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    60,
    2],⟨areaIndex (0,2,7),true,(63293/200000)⟩⟩,
    .regular ⟨.polynomial 5,[56,
    50,
    2],⟨areaIndex (1,3,8),true,(166023/500000)⟩⟩,
    .regular ⟨.polynomial 6,[52,
    51,
    2],⟨areaIndex (1,7,8),true,(311179/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    7,
    65,
    51,
    68],⟨areaIndex (2,7,8),true,(13241/125000)⟩⟩,
    .regular ⟨.polynomial 7,[43,
    49,
    2,
    52,
    58],⟨areaIndex (2,3,8),true,(27191/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,8),true,(27191/250000)⟩,
    ⟨areaIndex (2,7,8),true,(13241/125000)⟩,
    ⟨areaIndex (1,7,8),true,(311179/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(166023/500000)⟩,
    ⟨areaIndex (0,2,7),true,(63293/200000)⟩,
    ⟨areaIndex (6,7,8),true,(125179/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(73023/500000)⟩,
    ⟨areaIndex (2,6,7),true,(26093/200000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    73] ⟨areaIndex (0,3,8),true,(152003/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[74,
    61,
    67,
    73,
    5,
    63,
    54],⟨areaIndex (2,6,7),true,(65233/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[73,
    57,
    67,
    74,
    1,
    5,
    52],⟨areaIndex (3,6,8),true,(36523/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[67,
    54,
    59,
    66,
    5,
    4,
    52],⟨areaIndex (6,7,8),true,(125207/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[73,
    69,
    2],⟨areaIndex (0,2,7),true,(158233/500000)⟩⟩,
    .regular ⟨.polynomial 5,[65,
    59,
    2],⟨areaIndex (1,3,8),true,(83023/250000)⟩⟩,
    .regular ⟨.polynomial 6,[61,
    60,
    2],⟨areaIndex (1,7,8),true,(311207/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    7,
    74,
    60,
    77],⟨areaIndex (2,7,8),true,(3311/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,7,8),true,(3311/31250)⟩,
    ⟨areaIndex (1,7,8),true,(311207/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(83023/250000)⟩,
    ⟨areaIndex (0,2,7),true,(158233/500000)⟩,
    ⟨areaIndex (6,7,8),true,(125207/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(36523/250000)⟩,
    ⟨areaIndex (2,6,7),true,(65233/500000)⟩,
    ⟨areaIndex (0,3,8),true,(152003/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 7,[52,
    58,
    2,
    61,
    67],⟨areaIndex (2,3,8),true,(4351/40000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    82] ⟨areaIndex (0,3,8),true,(19003/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[81,
    65,
    75,
    82,
    0,
    4,
    60],⟨areaIndex (3,6,8),true,(18263/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[75,
    62,
    67,
    74,
    4,
    3,
    60],⟨areaIndex (6,7,8),true,(62607/500000)⟩⟩,
    .regular ⟨.polynomial 5,[72,
    66,
    1],⟨areaIndex (1,3,8),true,(41513/125000)⟩⟩,
    .regular ⟨.polynomial 6,[68,
    67,
    1],⟨areaIndex (1,7,8),true,(155607/500000)⟩⟩,
    .regular ⟨.polynomial 1,[9,
    5,
    81,
    67,
    84],⟨areaIndex (2,7,8),true,(52979/500000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [2,
    88] ⟨areaIndex (0,3,8),true,(152029/1000000)⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,8),true,(152029/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(52979/500000)⟩,
    ⟨areaIndex (1,7,8),true,(155607/500000)⟩,
    ⟨areaIndex (1,3,8),true,(41513/125000)⟩,
    ⟨areaIndex (6,7,8),true,(62607/500000)⟩,
    ⟨areaIndex (3,6,8),true,(18263/125000)⟩,
    ⟨areaIndex (0,3,8),true,(19003/125000)⟩,
    ⟨areaIndex (2,3,8),true,(4351/40000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[87,
    71,
    81,
    88,
    0,
    3,
    66],⟨areaIndex (3,6,8),true,(146107/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[81,
    68,
    73,
    80,
    3,
    2,
    66],⟨areaIndex (6,7,8),true,(3913/31250)⟩⟩,
    .regular ⟨.polynomial 5,[78,
    72,
    1],⟨areaIndex (1,3,8),true,(332107/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[74,
    73,
    1],⟨areaIndex (1,7,8),true,(19451/62500)⟩⟩,
    .regular ⟨.polynomial 7,[64,
    70,
    1,
    73,
    79],⟨areaIndex (2,3,8),true,(108779/1000000)⟩⟩,
    .support 2 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [2,
    94] ⟨areaIndex (0,3,8),true,(152031/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,8,false⟩,[93,
    77,
    87,
    94,
    0,
    3,
    72],⟨areaIndex (3,6,8),true,(36527/250000)⟩⟩,
    .regular ⟨.polynomial 5,[83,
    77,
    0],⟨areaIndex (1,3,8),true,(83027/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,3,8),true,(83027/250000)⟩,
    ⟨areaIndex (3,6,8),true,(36527/250000)⟩,
    ⟨areaIndex (0,3,8),true,(152031/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(108779/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(19451/62500)⟩,
    ⟨areaIndex (1,3,8),true,(332107/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(3913/31250)⟩,
    ⟨areaIndex (3,6,8),true,(146107/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def bounds : List Endpoint := state8

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage15Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed25 S ht hg hbox hs,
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

theorem bound262 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,3),true,(118399/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound603 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,7),true,(158233/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound688 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,8),true,(19451/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound695 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,8),true,(108779/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound707 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,8),true,(83027/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage15Areas
