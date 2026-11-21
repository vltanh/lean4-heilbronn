module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage61Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage77Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 77 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage77Areas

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
local notation "facts" => Context26.facts

theorem previous61 (hg : AllHold (SFact.Holds W) Context26.given) :
    AllHold (SFact.Holds W) Context20.given := by
  have hn : Context20.given.all (Context26.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(6691992287/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,9) false false [((1),[5,12]),
    ((-1),[0,12])] (6691992287/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound74 S ht (previous61 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound86 S ht (previous61 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(151081/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound106 S ht (previous61 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound166 S ht (previous61 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound202 S ht (previous61 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound204 S ht (previous61 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(47419/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage61Areas.bound206 S ht (previous61 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(47419/500000)⟩,
    ⟨areaIndex (4,6,8),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(61123/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(279/1000)⟩,
    ⟨areaIndex (1,5,7),true,(151081/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(151081/500000)⟩,
    ⟨areaIndex (1,2,9),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(151081/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(6691992287/10000000000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,1,8),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,9) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .affine (0,4,6,9)
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (1,2,5,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,5,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,5,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,5,6,8)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5]

def steps0 : List Step := [.regular ⟨.polynomial 0,[23,
    3,
    20],⟨areaIndex (0,4,9),true,(140419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[26,
    10,
    23,
    25,
    0,
    11,
    7],⟨areaIndex (4,6,9),true,(59261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[23,
    2,
    22,
    24,
    31,
    21,
    20],⟨areaIndex (1,2,6),true,(122067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[24,
    3,
    23,
    25,
    31,
    20,
    19],⟨areaIndex (1,3,6),true,(122067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[25,
    4,
    24,
    26,
    31,
    18,
    16],⟨areaIndex (1,6,7),true,(122067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[26,
    5,
    25,
    27,
    31,
    18,
    16],⟨areaIndex (1,6,8),true,(1857/15625)⟩⟩,
    .regular ⟨.polynomial 1,[29,
    26,
    4],⟨areaIndex (0,4,9),true,(152261/500000)⟩⟩,
    .regular ⟨.polynomial 2,[22,
    4,
    16],⟨areaIndex (1,2,5),true,(308067/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,2,5),true,(308067/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(152261/500000)⟩,
    ⟨areaIndex (1,6,8),true,(1857/15625)⟩,
    ⟨areaIndex (1,6,7),true,(122067/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(122067/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(122067/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(59261/500000)⟩,
    ⟨areaIndex (0,4,9),true,(140419/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 3,[23,
    4,
    15],⟨areaIndex (1,3,5),true,(308067/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[24,
    4,
    11],⟨areaIndex (1,5,7),true,(308067/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[25,
    4,
    11],⟨areaIndex (1,5,8),true,(19053/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[36,
    20,
    33,
    35,
    4,
    21,
    17],⟨areaIndex (4,6,9),true,(6087/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[33,
    12,
    32,
    34,
    41,
    4,
    30],⟨areaIndex (1,2,6),true,(15361/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[34,
    13,
    33,
    35,
    41,
    4,
    29],⟨areaIndex (1,3,6),true,(15361/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[35,
    14,
    34,
    36,
    41,
    4,
    26],⟨areaIndex (1,6,7),true,(15361/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[36,
    15,
    35,
    37,
    41,
    4,
    26],⟨areaIndex (1,6,8),true,(3061/25000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,8),true,(3061/25000)⟩,
    ⟨areaIndex (1,6,7),true,(15361/125000)⟩,
    ⟨areaIndex (1,3,6),true,(15361/125000)⟩,
    ⟨areaIndex (1,2,6),true,(15361/125000)⟩,
    ⟨areaIndex (4,6,9),true,(6087/50000)⟩,
    ⟨areaIndex (1,5,8),true,(19053/62500)⟩,
    ⟨areaIndex (1,5,7),true,(308067/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(308067/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 1,[39,
    36,
    4],⟨areaIndex (0,4,9),true,(15387/50000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    4,
    26],⟨areaIndex (1,2,5),true,(38611/125000)⟩⟩,
    .regular ⟨.polynomial 3,[33,
    4,
    25],⟨areaIndex (1,3,5),true,(38611/125000)⟩⟩,
    .regular ⟨.polynomial 4,[34,
    4,
    21],⟨areaIndex (1,5,7),true,(38611/125000)⟩⟩,
    .regular ⟨.polynomial 5,[35,
    4,
    21],⟨areaIndex (1,5,8),true,(7711/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[46,
    30,
    43,
    45,
    4,
    31,
    27],⟨areaIndex (4,6,9),true,(61089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[43,
    22,
    42,
    44,
    51,
    4,
    40],⟨areaIndex (1,2,6),true,(61501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[44,
    23,
    43,
    45,
    51,
    4,
    39],⟨areaIndex (1,3,6),true,(61501/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,6),true,(61501/500000)⟩,
    ⟨areaIndex (1,2,6),true,(61501/500000)⟩,
    ⟨areaIndex (4,6,9),true,(61089/500000)⟩,
    ⟨areaIndex (1,5,8),true,(7711/25000)⟩,
    ⟨areaIndex (1,5,7),true,(38611/125000)⟩,
    ⟨areaIndex (1,3,5),true,(38611/125000)⟩,
    ⟨areaIndex (1,2,5),true,(38611/125000)⟩,
    ⟨areaIndex (0,4,9),true,(15387/50000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[45,
    24,
    44,
    46,
    51,
    4,
    36],⟨areaIndex (1,6,7),true,(61501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[46,
    25,
    45,
    47,
    51,
    4,
    36],⟨areaIndex (1,6,8),true,(6147/50000)⟩⟩,
    .regular ⟨.polynomial 1,[49,
    46,
    4],⟨areaIndex (0,4,9),true,(154089/500000)⟩⟩,
    .regular ⟨.polynomial 2,[42,
    4,
    36],⟨areaIndex (1,2,5),true,(154501/500000)⟩⟩,
    .regular ⟨.polynomial 3,[43,
    4,
    35],⟨areaIndex (1,3,5),true,(154501/500000)⟩⟩,
    .regular ⟨.polynomial 4,[44,
    4,
    31],⟨areaIndex (1,5,7),true,(154501/500000)⟩⟩,
    .regular ⟨.polynomial 5,[45,
    4,
    31],⟨areaIndex (1,5,8),true,(15447/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[56,
    40,
    53,
    55,
    4,
    41,
    37],⟨areaIndex (4,6,9),true,(122237/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,9),true,(122237/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(15447/50000)⟩,
    ⟨areaIndex (1,5,7),true,(154501/500000)⟩,
    ⟨areaIndex (1,3,5),true,(154501/500000)⟩,
    ⟨areaIndex (1,2,5),true,(154501/500000)⟩,
    ⟨areaIndex (0,4,9),true,(154089/500000)⟩,
    ⟨areaIndex (1,6,8),true,(6147/50000)⟩,
    ⟨areaIndex (1,6,7),true,(61501/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[53,
    32,
    52,
    54,
    61,
    4,
    50],⟨areaIndex (1,2,6),true,(61509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[54,
    33,
    53,
    55,
    61,
    4,
    49],⟨areaIndex (1,3,6),true,(61509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[55,
    34,
    54,
    56,
    61,
    4,
    46],⟨areaIndex (1,6,7),true,(61509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[56,
    35,
    55,
    57,
    61,
    4,
    46],⟨areaIndex (1,6,8),true,(123009/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[59,
    56,
    4],⟨areaIndex (0,4,9),true,(308237/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[52,
    4,
    46],⟨areaIndex (1,2,5),true,(154509/500000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    4,
    45],⟨areaIndex (1,3,5),true,(154509/500000)⟩⟩,
    .regular ⟨.polynomial 4,[54,
    4,
    41],⟨areaIndex (1,5,7),true,(154509/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,5,7),true,(154509/500000)⟩,
    ⟨areaIndex (1,3,5),true,(154509/500000)⟩,
    ⟨areaIndex (1,2,5),true,(154509/500000)⟩,
    ⟨areaIndex (0,4,9),true,(308237/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(123009/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(61509/500000)⟩,
    ⟨areaIndex (1,3,6),true,(61509/500000)⟩,
    ⟨areaIndex (1,2,6),true,(61509/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 5,[55,
    4,
    41],⟨areaIndex (1,5,8),true,(309009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[66,
    50,
    63,
    65,
    4,
    51,
    47],⟨areaIndex (4,6,9),true,(24449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[63,
    42,
    62,
    64,
    71,
    4,
    60],⟨areaIndex (1,2,6),true,(6151/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,3,false⟩,[64,
    43,
    63,
    65,
    71,
    4,
    59],⟨areaIndex (1,3,6),true,(6151/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[65,
    44,
    64,
    66,
    71,
    4,
    56],⟨areaIndex (1,6,7),true,(6151/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[66,
    45,
    65,
    67,
    71,
    4,
    56],⟨areaIndex (1,6,8),true,(123019/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[69,
    66,
    4],⟨areaIndex (0,4,9),true,(61649/200000)⟩⟩,
    .regular ⟨.polynomial 2,[62,
    4,
    56],⟨areaIndex (1,2,5),true,(15451/50000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,2,5),true,(15451/50000)⟩,
    ⟨areaIndex (0,4,9),true,(61649/200000)⟩,
    ⟨areaIndex (1,6,8),true,(123019/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(6151/50000)⟩,
    ⟨areaIndex (1,3,6),true,(6151/50000)⟩,
    ⟨areaIndex (1,2,6),true,(6151/50000)⟩,
    ⟨areaIndex (4,6,9),true,(24449/200000)⟩,
    ⟨areaIndex (1,5,8),true,(309009/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 3,[63,
    4,
    55],⟨areaIndex (1,3,5),true,(15451/50000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    4,
    51],⟨areaIndex (1,5,7),true,(15451/50000)⟩⟩,
    .regular ⟨.polynomial 5,[65,
    4,
    51],⟨areaIndex (1,5,8),true,(309019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[76,
    60,
    73,
    75,
    4,
    61,
    57],⟨areaIndex (4,6,9),true,(61123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,8,false⟩,[73,
    52,
    72,
    74,
    78,
    1,
    63],⟨areaIndex (1,6,8),true,(6151/50000)⟩⟩,
    .regular ⟨.polynomial 1,[76,
    73,
    1],⟨areaIndex (0,4,9),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 5,[69,
    1,
    55],⟨areaIndex (1,5,8),true,(15451/50000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,8),true,(15451/50000)⟩,
    ⟨areaIndex (0,4,9),true,(154123/500000)⟩,
    ⟨areaIndex (1,6,8),true,(6151/50000)⟩,
    ⟨areaIndex (4,6,9),true,(61123/500000)⟩,
    ⟨areaIndex (1,5,8),true,(309019/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(15451/50000)⟩,
    ⟨areaIndex (1,3,5),true,(15451/50000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def bounds : List Endpoint := state6

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage77Coordinates.final_holds S ht hg
  have hs := Context26.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed29 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  exact h7

theorem bound170 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (3,4,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound352 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,2,5),true,(15451/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound353 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,3,5),true,(15451/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound354 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,5,7),true,(15451/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound363 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,6,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound365 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound366 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,5,8),true,(15451/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage77Areas
