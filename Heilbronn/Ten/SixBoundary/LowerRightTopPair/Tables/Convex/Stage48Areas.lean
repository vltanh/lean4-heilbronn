module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage46Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage48Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 48 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage48Areas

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
local notation "facts" => Context19.facts

theorem previous46 (hg : AllHold (SFact.Holds W) Context19.given) :
    AllHold (SFact.Holds W) Context17.given := by
  have hn : Context17.given.all (Context19.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound30 S ht (previous46 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(19353/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound38 S ht (previous46 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound46 S ht (previous46 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound78 S ht (previous46 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (19956226851/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound114 S ht (previous46 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound166 S ht (previous46 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound202 S ht (previous46 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(93/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(61123/500000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(14429/125000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(14429/125000)⟩,
    ⟨areaIndex (1,2,5),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,4),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),false,(216031/250000)⟩,
    ⟨areaIndex (0,4,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(19353/62500)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(208470807119/250000000000)⟩,
    ⟨areaIndex (0,3,4),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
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

def relation3 : Relation := .plucker ⟨3,1,2,4,7⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,2,5,6)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,3,4,6)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,3,6,8)
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (1,2,4,6)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,3,4,6)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,4,6,7)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,5,6,7)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨7,1,2,3,5⟩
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[19,
    10,
    14],⟨areaIndex (1,2,4),true,(37679/125000)⟩⟩,
    .regular ⟨.polynomial 1,[18,
    8,
    15],⟨areaIndex (1,3,4),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    3,
    14],⟨areaIndex (1,4,7),true,(165339/500000)⟩⟩,
    .regular ⟨.polynomial 3,[25,
    9,
    1,
    14,
    18],⟨areaIndex (2,3,4),true,(46747/500000)⟩⟩,
    .regular ⟨.polynomial 4,[22,
    10,
    1,
    15,
    19],⟨areaIndex (2,4,7),true,(98721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[41,
    14,
    30,
    40,
    38,
    1,
    13],⟨areaIndex (3,4,6),true,(61157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[42,
    15,
    31,
    41,
    33,
    1,
    8],⟨areaIndex (4,6,7),true,(7689/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[39,
    1,
    35,
    38,
    47,
    29,
    6],⟨areaIndex (1,2,6),true,(23249/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,2,6),true,(23249/200000)⟩,
    ⟨areaIndex (4,6,7),true,(7689/62500)⟩,
    ⟨areaIndex (3,4,6),true,(61157/500000)⟩,
    ⟨areaIndex (2,4,7),true,(98721/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(46747/500000)⟩,
    ⟨areaIndex (1,4,7),true,(165339/500000)⟩,
    ⟨areaIndex (1,3,4),true,(154123/500000)⟩,
    ⟨areaIndex (1,2,4),true,(37679/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[40,
    2,
    36,
    39,
    46,
    24,
    5],⟨areaIndex (1,6,7),true,(119507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[35,
    2,
    33,
    37,
    39,
    14,
    12],⟨areaIndex (3,6,8),true,(123843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[31,
    20,
    24,
    2,
    49,
    47,
    39],⟨areaIndex (0,5,6),true,(118273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[31,
    20,
    24,
    3,
    8,
    6,
    13],⟨areaIndex (4,6,7),true,(15759/125000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    47,
    21],⟨areaIndex (0,2,5),true,(304273/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[41,
    44,
    7],⟨areaIndex (0,3,4),true,(154157/500000)⟩⟩,
    .regular ⟨.polynomial 7,[45,
    37,
    4],⟨areaIndex (0,3,8),true,(309843/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[29,
    7,
    25],⟨areaIndex (1,2,4),true,(60449/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,2,4),true,(60449/200000)⟩,
    ⟨areaIndex (0,3,8),true,(309843/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(154157/500000)⟩,
    ⟨areaIndex (0,2,5),true,(304273/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(15759/125000)⟩,
    ⟨areaIndex (0,5,6),true,(118273/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(123843/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(119507/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 9,[30,
    33,
    10],⟨areaIndex (1,3,4),true,(154157/500000)⟩⟩,
    .regular ⟨.polynomial 10,[31,
    8,
    5],⟨areaIndex (1,4,7),true,(338579/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[40,
    24,
    1,
    29,
    33],⟨areaIndex (2,3,4),true,(9351/100000)⟩⟩,
    .regular ⟨.polynomial 4,[37,
    25,
    1,
    30,
    34],⟨areaIndex (2,4,7),true,(50281/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[56,
    29,
    9,
    55,
    6,
    1,
    28],⟨areaIndex (3,4,6),true,(15293/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[53,
    0,
    49,
    52,
    61,
    43,
    5],⟨areaIndex (1,2,6),true,(7271/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[54,
    1,
    50,
    53,
    60,
    38,
    4],⟨areaIndex (1,6,7),true,(30097/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[49,
    11,
    47,
    51,
    8,
    28,
    26],⟨areaIndex (3,6,8),true,(31159/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,8),true,(31159/250000)⟩,
    ⟨areaIndex (1,6,7),true,(30097/250000)⟩,
    ⟨areaIndex (1,2,6),true,(7271/62500)⟩,
    ⟨areaIndex (3,4,6),true,(15293/125000)⟩,
    ⟨areaIndex (2,4,7),true,(50281/500000)⟩,
    ⟨areaIndex (2,3,4),true,(9351/100000)⟩,
    ⟨areaIndex (1,4,7),true,(338579/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(154157/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[45,
    34,
    38,
    2,
    63,
    11,
    53],⟨areaIndex (0,5,6),true,(121707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[45,
    34,
    38,
    3,
    7,
    5,
    27],⟨areaIndex (4,6,7),true,(25479/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    61,
    35],⟨areaIndex (0,2,5),true,(307707/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[55,
    58,
    6],⟨areaIndex (0,3,4),true,(38543/125000)⟩⟩,
    .regular ⟨.polynomial 7,[59,
    51,
    4],⟨areaIndex (0,3,8),true,(77659/250000)⟩⟩,
    .regular ⟨.polynomial 8,[43,
    7,
    39],⟨areaIndex (1,2,4),true,(4724/15625)⟩⟩,
    .regular ⟨.polynomial 9,[44,
    47,
    9],⟨areaIndex (1,3,4),true,(38543/125000)⟩⟩,
    .regular ⟨.polynomial 10,[45,
    8,
    5],⟨areaIndex (1,4,7),true,(340783/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,4,7),true,(340783/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(38543/125000)⟩,
    ⟨areaIndex (1,2,4),true,(4724/15625)⟩,
    ⟨areaIndex (0,3,8),true,(77659/250000)⟩,
    ⟨areaIndex (0,3,4),true,(38543/125000)⟩,
    ⟨areaIndex (0,2,5),true,(307707/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(25479/200000)⟩,
    ⟨areaIndex (0,5,6),true,(121707/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 3,[54,
    38,
    1,
    43,
    47],⟨areaIndex (2,3,4),true,(93517/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[51,
    39,
    1,
    44,
    48],⟨areaIndex (2,4,7),true,(4043/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[70,
    43,
    9,
    69,
    6,
    1,
    42],⟨areaIndex (3,4,6),true,(7647/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[67,
    0,
    63,
    66,
    75,
    57,
    5],⟨areaIndex (1,2,6),true,(58173/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[68,
    1,
    64,
    67,
    74,
    52,
    4],⟨areaIndex (1,6,7),true,(60317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[63,
    11,
    61,
    65,
    8,
    42,
    40],⟨areaIndex (3,6,8),true,(25017/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[59,
    48,
    52,
    2,
    77,
    11,
    67],⟨areaIndex (0,5,6),true,(122173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[59,
    48,
    52,
    3,
    7,
    5,
    41],⟨areaIndex (4,6,7),true,(25553/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,7),true,(25553/200000)⟩,
    ⟨areaIndex (0,5,6),true,(122173/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(25017/200000)⟩,
    ⟨areaIndex (1,6,7),true,(60317/500000)⟩,
    ⟨areaIndex (1,2,6),true,(58173/500000)⟩,
    ⟨areaIndex (3,4,6),true,(7647/62500)⟩,
    ⟨areaIndex (2,4,7),true,(4043/40000)⟩,
    ⟨areaIndex (2,3,4),true,(93517/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 5,[1,
    75,
    49],⟨areaIndex (0,2,5),true,(308173/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[69,
    72,
    6],⟨areaIndex (0,3,4),true,(4818/15625)⟩⟩,
    .regular ⟨.polynomial 7,[73,
    65,
    4],⟨areaIndex (0,3,8),true,(62217/200000)⟩⟩,
    .regular ⟨.polynomial 8,[57,
    7,
    53],⟨areaIndex (1,2,4),true,(151173/500000)⟩⟩,
    .regular ⟨.polynomial 9,[58,
    61,
    9],⟨areaIndex (1,3,4),true,(4818/15625)⟩⟩,
    .regular ⟨.polynomial 10,[59,
    8,
    5],⟨areaIndex (1,4,7),true,(341399/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[68,
    52,
    1,
    57,
    61],⟨areaIndex (2,3,4),true,(93519/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    53,
    1,
    58,
    62],⟨areaIndex (2,4,7),true,(101219/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,7),true,(101219/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(93519/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(341399/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(4818/15625)⟩,
    ⟨areaIndex (1,2,4),true,(151173/500000)⟩,
    ⟨areaIndex (0,3,8),true,(62217/200000)⟩,
    ⟨areaIndex (0,3,4),true,(4818/15625)⟩,
    ⟨areaIndex (0,2,5),true,(308173/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[84,
    57,
    9,
    83,
    6,
    1,
    56],⟨areaIndex (3,4,6),true,(122353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,2,false⟩,[81,
    0,
    77,
    80,
    89,
    71,
    5],⟨areaIndex (1,2,6),true,(116347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[82,
    1,
    78,
    81,
    88,
    66,
    4],⟨areaIndex (1,6,7),true,(120703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[77,
    11,
    75,
    79,
    8,
    56,
    54],⟨areaIndex (3,6,8),true,(31311/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[73,
    62,
    66,
    2,
    91,
    11,
    81],⟨areaIndex (0,5,6),true,(30559/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[73,
    62,
    66,
    3,
    7,
    5,
    55],⟨areaIndex (4,6,7),true,(31967/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    89,
    63],⟨areaIndex (0,2,5),true,(77059/250000)⟩⟩,
    .regular ⟨.polynomial 6,[83,
    86,
    6],⟨areaIndex (0,3,4),true,(308353/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,4),true,(308353/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(77059/250000)⟩,
    ⟨areaIndex (4,6,7),true,(31967/250000)⟩,
    ⟨areaIndex (0,5,6),true,(30559/250000)⟩,
    ⟨areaIndex (3,6,8),true,(31311/250000)⟩,
    ⟨areaIndex (1,6,7),true,(120703/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(116347/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(122353/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 7,[87,
    79,
    4],⟨areaIndex (0,3,8),true,(77811/250000)⟩⟩,
    .regular ⟨.polynomial 10,[71,
    6,
    3],⟨areaIndex (1,4,7),true,(341571/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[76,
    64,
    0,
    69,
    73],⟨areaIndex (2,4,7),true,(101259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[95,
    68,
    6,
    94,
    3,
    12,
    67],⟨areaIndex (3,4,6),true,(61177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[92,
    0,
    88,
    91,
    98,
    76,
    2],⟨areaIndex (1,6,7),true,(60361/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[87,
    7,
    85,
    89,
    4,
    66,
    64],⟨areaIndex (3,6,8),true,(62647/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[83,
    72,
    76,
    12,
    101,
    7,
    91],⟨areaIndex (0,5,6),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[83,
    72,
    76,
    13,
    5,
    4,
    65],⟨areaIndex (4,6,7),true,(127897/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,7),true,(127897/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(24449/200000)⟩,
    ⟨areaIndex (3,6,8),true,(62647/500000)⟩,
    ⟨areaIndex (1,6,7),true,(60361/500000)⟩,
    ⟨areaIndex (3,4,6),true,(61177/500000)⟩,
    ⟨areaIndex (2,4,7),true,(101259/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(341571/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(77811/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 5,[1,
    99,
    73],⟨areaIndex (0,2,5),true,(61649/200000)⟩⟩,
    .regular ⟨.polynomial 6,[93,
    96,
    5],⟨areaIndex (0,3,4),true,(154177/500000)⟩⟩,
    .regular ⟨.polynomial 7,[97,
    89,
    4],⟨areaIndex (0,3,8),true,(155647/500000)⟩⟩,
    .regular ⟨.polynomial 9,[81,
    84,
    7],⟨areaIndex (1,3,4),true,(154177/500000)⟩⟩,
    .regular ⟨.polynomial 10,[82,
    7,
    4],⟨areaIndex (1,4,7),true,(341619/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[87,
    75,
    0,
    80,
    84],⟨areaIndex (2,4,7),true,(10127/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,1,7,false⟩,[102,
    10,
    98,
    101,
    108,
    86,
    1],⟨areaIndex (1,6,7),true,(120727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[103,
    11,
    99,
    102,
    105,
    82,
    1],⟨areaIndex (2,6,7),true,(46961/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,6,7),true,(46961/500000)⟩,
    ⟨areaIndex (1,6,7),true,(120727/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(10127/100000)⟩,
    ⟨areaIndex (1,4,7),true,(341619/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(154177/500000)⟩,
    ⟨areaIndex (0,3,8),true,(155647/500000)⟩,
    ⟨areaIndex (0,3,4),true,(154177/500000)⟩,
    ⟨areaIndex (0,2,5),true,(61649/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[98,
    8,
    96,
    100,
    5,
    77,
    75],⟨areaIndex (3,6,8),true,(125309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[94,
    83,
    87,
    23,
    112,
    8,
    102],⟨areaIndex (0,5,6),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[94,
    83,
    87,
    24,
    5,
    4,
    76],⟨areaIndex (4,6,7),true,(25581/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    110,
    84],⟨areaIndex (0,2,5),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 7,[107,
    99,
    3],⟨areaIndex (0,3,8),true,(311309/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[91,
    6,
    2],⟨areaIndex (1,4,7),true,(5338/15625)⟩⟩,
    .regular ⟨.polynomial 11,[91,
    7,
    78],⟨areaIndex (1,5,7),true,(306727/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[97,
    85,
    1,
    90,
    94],⟨areaIndex (2,4,7),true,(101273/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,7),true,(101273/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(306727/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(5338/15625)⟩,
    ⟨areaIndex (0,3,8),true,(311309/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(154123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(25581/200000)⟩,
    ⟨areaIndex (0,5,6),true,(61123/500000)⟩,
    ⟨areaIndex (3,6,8),true,(125309/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 12,[98,
    84,
    1,
    91,
    95],⟨areaIndex (2,5,7),true,(4657/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[107,
    6,
    105,
    109,
    4,
    86,
    84],⟨areaIndex (3,6,8),true,(125313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[102,
    91,
    95,
    32,
    4,
    2,
    84],⟨areaIndex (4,6,7),true,(127907/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[114,
    106,
    1],⟨areaIndex (0,3,8),true,(311313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[110,
    1,
    108,
    112,
    0,
    89,
    87],⟨areaIndex (3,6,8),true,(62657/500000)⟩⟩,
    .regular ⟨.polynomial 7,[116,
    108,
    0],⟨areaIndex (0,3,8),true,(155657/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,8),true,(155657/500000)⟩,
    ⟨areaIndex (3,6,8),true,(62657/500000)⟩,
    ⟨areaIndex (0,3,8),true,(311313/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(127907/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(125313/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(4657/50000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def bounds : List Endpoint := state10

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage48Coordinates.final_holds S ht hg
  have hs := Context19.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed40 S ht hg hbox hs,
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
  exact h11

theorem bound340 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (2,3,4),true,(93519/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound388 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,3,4),true,(154177/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound396 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,3,4),true,(154177/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound404 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (2,6,7),true,(46961/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound409 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,5,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound411 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,2,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound423 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (2,5,7),true,(4657/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound440 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (3,6,8),true,(62657/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound446 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,3,8),true,(155657/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage48Areas
