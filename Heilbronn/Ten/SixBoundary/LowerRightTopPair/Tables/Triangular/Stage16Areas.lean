module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage15Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 16 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Areas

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

theorem previous15 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context7.given := by
  have hn : Context7.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(935870643/2000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (935870643/2000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(120541832051/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (120541832051/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(331761/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound38 S ht (previous15 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(154377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound40 S ht (previous15 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(8880863057/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (8880863057/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound46 S ht (previous15 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(328353/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound66 S ht (previous15 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(307091/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound68 S ht (previous15 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound76 S ht (previous15 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(103757/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound84 S ht (previous15 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(100739/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound96 S ht (previous15 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(521687/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (521687/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(147529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound100 S ht (previous15 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound108 S ht (previous15 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(103757/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound118 S ht (previous15 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(213064430571/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (213064430571/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(4205593/10000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (4205593/10000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(58216201/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (58216201/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(140677/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage15Areas.bound204 S ht (previous15 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(156267377/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (156267377/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage16Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(156267377/250000000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(140677/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(58216201/200000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(213064430571/500000000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(103757/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,7),true,(301201/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,8),true,(279/1000)⟩,
    ⟨areaIndex (1,4,7),true,(147529/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(521687/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,9),true,(100739/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,2,9),true,(103757/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(307091/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(328353/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(8880863057/15625000000)⟩,
    ⟨areaIndex (0,3,9),true,(154377/500000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(331761/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(216737/250000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,1,9),false,(120541832051/200000000000)⟩,
    ⟨areaIndex (0,1,9),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(935870643/2000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (3,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,1,3,4,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def terms6 : SignedPoly := [((1),[(4,5,8)]),
    ((-1),[(1,5,8)]),
    ((-93/125),[])]
def clause6 : Clause := [(terms6.index facts).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,5,1)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms7 : SignedPoly := [((1),[(0,1,9),
    (0,3,9)]),
    ((-1023/1000),[(0,1,9)]),
    ((1023/1000),[(0,1,3)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms8 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 1) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation13 : Relation := .affine (0,1,6,9)
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,2,6,8)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,2,6,9)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,3,4,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,3,6,8)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,3,6,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,4,6,7)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,4,8,9)
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,6,7,8)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,6,7,9)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,2,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,4,5,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,4,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,5,6,7)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (2,4,8,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (4,6,8,9)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨1,4,5,6,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨4,2,3,8,9⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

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
    clause28,
    clause29,
    clause30,
    clause31,
    clause32,
    clause33]

def steps0 : List Step := [.regular ⟨.polynomial 0,[16,
    15,
    3],⟨areaIndex (3,8,9),false,(733/3125)⟩⟩,
    .regular ⟨.polynomial 1,[57,
    4,
    45,
    16,
    0],⟨areaIndex (0,4,9),true,(15929/100000)⟩⟩,
    .regular ⟨.polynomial 2,[41,
    19,
    39,
    21,
    15],⟨areaIndex (1,3,4),true,(148277/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[0,
    15,
    41,
    20,
    21],⟨areaIndex (1,3,8),true,(373/4000)⟩⟩,
    .regular ⟨.polynomial 4,[42,
    10,
    36,
    16,
    22],⟨areaIndex (1,7,8),true,(93087/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[40,
    11,
    37,
    15,
    35],⟨areaIndex (4,5,7),true,(60659/500000)⟩⟩,
    .regular ⟨.polynomial 6,[15],⟨areaIndex (1,5,8),true,(226459/500000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [73,
    62] ⟨areaIndex (0,1,3),true,(30997/250000)⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,3),true,(30997/250000)⟩,
    ⟨areaIndex (1,5,8),true,(226459/500000)⟩,
    ⟨areaIndex (4,5,7),true,(60659/500000)⟩,
    ⟨areaIndex (1,7,8),true,(93087/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(373/4000)⟩,
    ⟨areaIndex (1,3,4),true,(148277/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(15929/100000)⟩,
    ⟨areaIndex (3,8,9),false,(733/3125)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.support 8 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [50,
    42] ⟨areaIndex (1,2,4),true,(147601/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [40,
    25] ⟨areaIndex (1,3,4),true,(82151/500000)⟩,
    .support 10 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [38,
    44] ⟨areaIndex (1,4,7),true,(147601/1000000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    27] ⟨areaIndex (3,4,6),true,(20711/125000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [35,
    28] ⟨areaIndex (2,3,4),true,(82151/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[82,
    46,
    66,
    81,
    75,
    54,
    36],⟨areaIndex (2,6,8),true,(166933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[83,
    47,
    67,
    82,
    75,
    54,
    36],⟨areaIndex (2,6,9),true,(16513/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[84,
    48,
    68,
    83,
    73,
    11,
    32],⟨areaIndex (3,6,8),true,(177569/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,8),true,(177569/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(16513/125000)⟩,
    ⟨areaIndex (2,6,8),true,(166933/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(82151/500000)⟩,
    ⟨areaIndex (3,4,6),true,(20711/125000)⟩,
    ⟨areaIndex (1,4,7),true,(147601/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(82151/500000)⟩,
    ⟨areaIndex (1,2,4),true,(147601/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[85,
    49,
    69,
    84,
    72,
    52,
    31],⟨areaIndex (3,6,9),true,(68709/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[86,
    50,
    70,
    85,
    63,
    12,
    23],⟨areaIndex (6,7,8),true,(88397/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[87,
    51,
    71,
    86,
    63,
    44,
    22],⟨areaIndex (6,7,9),true,(137687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[84,
    46,
    66,
    87,
    73,
    54,
    27],⟨areaIndex (4,5,6),true,(1217/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[84,
    41,
    70,
    83,
    72,
    44,
    14],⟨areaIndex (4,6,7),true,(15643/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[85,
    42,
    71,
    84,
    19,
    43,
    29],⟨areaIndex (4,6,9),true,(5091/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[82,
    36,
    72,
    81,
    92,
    65,
    64],⟨areaIndex (1,2,6),true,(57667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[83,
    37,
    73,
    82,
    90,
    61,
    51],⟨areaIndex (1,6,7),true,(57667/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,6,7),true,(57667/500000)⟩,
    ⟨areaIndex (1,2,6),true,(57667/500000)⟩,
    ⟨areaIndex (4,6,9),true,(5091/50000)⟩,
    ⟨areaIndex (4,6,7),true,(15643/125000)⟩,
    ⟨areaIndex (4,5,6),true,(1217/10000)⟩,
    ⟨areaIndex (6,7,9),true,(137687/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(88397/500000)⟩,
    ⟨areaIndex (3,6,9),true,(68709/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[75,
    27,
    68,
    22,
    16,
    14,
    20],⟨areaIndex (1,3,9),true,(53587/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,1,8,false⟩,[59,
    5,
    54,
    58,
    56,
    18],⟨areaIndex (1,6,8),true,(130477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,4,8,false⟩,[60,
    6,
    55,
    59,
    56,
    35],⟨areaIndex (4,6,8),false,(134381/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[43,
    30,
    38,
    42,
    17,
    58],⟨areaIndex (1,4,9),true,(98029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[44,
    31,
    39,
    43,
    15,
    51],⟨areaIndex (2,4,9),true,(98029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[2,
    30,
    32,
    7,
    20,
    6,
    70],⟨areaIndex (1,2,9),true,(10631/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[3,
    31,
    33,
    8,
    19,
    6,
    25],⟨areaIndex (1,7,9),true,(106367/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[36,
    31,
    34,
    35,
    64,
    7,
    5],⟨areaIndex (1,6,9),true,(50949/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,6,9),true,(50949/500000)⟩,
    ⟨areaIndex (1,7,9),true,(106367/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(10631/100000)⟩,
    ⟨areaIndex (2,4,9),true,(98029/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(98029/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(134381/250000)⟩,
    ⟨areaIndex (1,6,8),true,(130477/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(53587/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 13,[100,
    79,
    0],⟨areaIndex (0,1,9),true,(143949/500000)⟩⟩,
    .regular ⟨.polynomial 14,[96,
    81,
    19],⟨areaIndex (0,2,8),true,(352933/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[97,
    81,
    19],⟨areaIndex (0,2,9),true,(39763/125000)⟩⟩,
    .regular ⟨.polynomial 16,[88,
    94,
    23],⟨areaIndex (0,3,4),true,(43961/125000)⟩⟩,
    .regular ⟨.polynomial 17,[95,
    84,
    20],⟨areaIndex (0,3,8),true,(363569/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[96,
    84,
    20],⟨areaIndex (0,3,9),true,(161709/500000)⟩⟩,
    .regular ⟨.polynomial 19,[91,
    87,
    17],⟨areaIndex (0,4,7),true,(38893/125000)⟩⟩,
    .regular ⟨.polynomial 20,[83,
    37,
    42],⟨areaIndex (0,4,8),true,(34529/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,8),true,(34529/100000)⟩,
    ⟨areaIndex (0,4,7),true,(38893/125000)⟩,
    ⟨areaIndex (0,3,9),true,(161709/500000)⟩,
    ⟨areaIndex (0,3,8),true,(363569/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(43961/125000)⟩,
    ⟨areaIndex (0,2,9),true,(39763/125000)⟩,
    ⟨areaIndex (0,2,8),true,(352933/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(143949/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 21,[89,
    88,
    22],⟨areaIndex (0,7,8),true,(181397/500000)⟩⟩,
    .regular ⟨.polynomial 22,[90,
    88,
    22],⟨areaIndex (0,7,9),true,(323687/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[71,
    19,
    63],⟨areaIndex (1,2,5),true,(150667/500000)⟩⟩,
    .regular ⟨.polynomial 24,[72,
    76,
    23],⟨areaIndex (1,4,5),true,(3077/10000)⟩⟩,
    .regular ⟨.polynomial 25,[69,
    16,
    47],⟨areaIndex (1,4,8),true,(284029/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[74,
    21,
    47],⟨areaIndex (1,5,7),true,(150667/500000)⟩⟩,
    .regular ⟨.polynomial 27,[66,
    17,
    49],⟨areaIndex (2,4,8),true,(284029/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[50,
    25,
    48],⟨areaIndex (4,6,8),true,(14391/50000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,8),true,(14391/50000)⟩,
    ⟨areaIndex (2,4,8),true,(284029/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(150667/500000)⟩,
    ⟨areaIndex (1,4,8),true,(284029/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(3077/10000)⟩,
    ⟨areaIndex (1,2,5),true,(150667/500000)⟩,
    ⟨areaIndex (0,7,9),true,(323687/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(181397/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[12,
    96,
    107,
    8,
    105],⟨areaIndex (0,4,6),true,(49697/500000)⟩⟩,
    .regular ⟨.polynomial 1,[11,
    52,
    93,
    64,
    48],⟨areaIndex (0,4,9),true,(10319/62500)⟩⟩,
    .regular ⟨.polynomial 3,[40,
    62,
    88,
    67,
    68],⟨areaIndex (1,3,8),true,(96747/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[89,
    57,
    40,
    63,
    69],⟨areaIndex (1,7,8),true,(93103/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[85,
    45,
    7,
    81,
    86],⟨areaIndex (1,6,8),true,(131373/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    59,
    42,
    63,
    83],⟨areaIndex (4,5,7),true,(131937/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[41,
    57,
    7,
    69,
    70],⟨areaIndex (2,4,9),true,(99141/1000000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [22,
    110] ⟨areaIndex (0,1,3),true,(63971/500000)⟩]
def state6 : List Endpoint := [⟨areaIndex (0,1,3),true,(63971/500000)⟩,
    ⟨areaIndex (2,4,9),true,(99141/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(131937/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(131373/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(93103/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(96747/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(10319/62500)⟩,
    ⟨areaIndex (0,4,6),true,(49697/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.support 8 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [13,
    90] ⟨areaIndex (1,2,4),true,(73833/500000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [12,
    73] ⟨areaIndex (1,3,4),true,(167263/1000000)⟩,
    .support 10 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [12,
    92] ⟨areaIndex (1,4,7),true,(73833/500000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    75] ⟨areaIndex (3,4,6),true,(21187/125000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [13,
    76] ⟨areaIndex (2,3,4),true,(167263/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[130,
    94,
    12,
    129,
    27,
    102,
    14],⟨areaIndex (2,6,8),true,(91313/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[131,
    95,
    13,
    130,
    27,
    32,
    7],⟨areaIndex (2,6,9),true,(144181/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[132,
    96,
    14,
    131,
    26,
    12,
    80],⟨areaIndex (3,6,8),true,(92999/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,8),true,(92999/500000)⟩,
    ⟨areaIndex (2,6,9),true,(144181/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(91313/500000)⟩,
    ⟨areaIndex (2,3,4),true,(167263/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(21187/125000)⟩,
    ⟨areaIndex (1,4,7),true,(73833/500000)⟩,
    ⟨areaIndex (1,3,4),true,(167263/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(73833/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[133,
    97,
    15,
    132,
    26,
    39,
    79],⟨areaIndex (3,6,9),true,(28361/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[134,
    98,
    16,
    133,
    24,
    13,
    71],⟨areaIndex (6,7,8),true,(183649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[135,
    99,
    17,
    134,
    24,
    35,
    70],⟨areaIndex (6,7,9),true,(141687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[132,
    35,
    114,
    135,
    121,
    23,
    75],⟨areaIndex (4,5,6),true,(7883/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[132,
    89,
    118,
    131,
    29,
    92,
    14],⟨areaIndex (4,6,7),true,(25441/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[133,
    90,
    119,
    132,
    19,
    14,
    77],⟨areaIndex (4,6,9),true,(10341/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[130,
    84,
    120,
    129,
    140,
    113,
    27],⟨areaIndex (1,2,6),true,(28837/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[131,
    85,
    121,
    130,
    138,
    109,
    25],⟨areaIndex (1,6,7),true,(28837/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,6,7),true,(28837/250000)⟩,
    ⟨areaIndex (1,2,6),true,(28837/250000)⟩,
    ⟨areaIndex (4,6,9),true,(10341/100000)⟩,
    ⟨areaIndex (4,6,7),true,(25441/200000)⟩,
    ⟨areaIndex (4,5,6),true,(7883/62500)⟩,
    ⟨areaIndex (6,7,9),true,(141687/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(183649/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28361/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[123,
    75,
    116,
    22,
    16,
    14,
    21],⟨areaIndex (1,3,9),true,(5533/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[89,
    76,
    84,
    88,
    15,
    28],⟨areaIndex (1,4,9),true,(24949/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[90,
    77,
    85,
    89,
    13,
    27],⟨areaIndex (2,4,9),true,(24949/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[48,
    76,
    78,
    5,
    18,
    4,
    116],⟨areaIndex (1,2,9),true,(26581/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[49,
    77,
    79,
    6,
    17,
    4,
    24],⟨areaIndex (1,7,9),true,(106391/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[82,
    77,
    80,
    81,
    110,
    5,
    24],⟨areaIndex (1,6,9),true,(51017/500000)⟩⟩,
    .regular ⟨.polynomial 13,[146,
    125,
    0],⟨areaIndex (0,1,9),true,(144017/500000)⟩⟩,
    .regular ⟨.polynomial 14,[142,
    127,
    17],⟨areaIndex (0,2,8),true,(184313/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,8),true,(184313/500000)⟩,
    ⟨areaIndex (0,1,9),true,(144017/500000)⟩,
    ⟨areaIndex (1,6,9),true,(51017/500000)⟩,
    ⟨areaIndex (1,7,9),true,(106391/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(26581/250000)⟩,
    ⟨areaIndex (2,4,9),true,(24949/250000)⟩,
    ⟨areaIndex (1,4,9),true,(24949/250000)⟩,
    ⟨areaIndex (1,3,9),true,(5533/50000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 15,[143,
    127,
    17],⟨areaIndex (0,2,9),true,(330181/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[32,
    140,
    21],⟨areaIndex (0,3,4),true,(36189/100000)⟩⟩,
    .regular ⟨.polynomial 17,[141,
    130,
    18],⟨areaIndex (0,3,8),true,(185999/500000)⟩⟩,
    .regular ⟨.polynomial 18,[142,
    130,
    18],⟨areaIndex (0,3,9),true,(65561/200000)⟩⟩,
    .regular ⟨.polynomial 19,[35,
    133,
    15],⟨areaIndex (0,4,7),true,(319599/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[129,
    35,
    88],⟨areaIndex (0,4,8),true,(5486/15625)⟩⟩,
    .regular ⟨.polynomial 21,[135,
    134,
    20],⟨areaIndex (0,7,8),true,(369649/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[136,
    134,
    20],⟨areaIndex (0,7,9),true,(327687/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,7,9),true,(327687/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(369649/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(5486/15625)⟩,
    ⟨areaIndex (0,4,7),true,(319599/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(65561/200000)⟩,
    ⟨areaIndex (0,3,8),true,(185999/500000)⟩,
    ⟨areaIndex (0,3,4),true,(36189/100000)⟩,
    ⟨areaIndex (0,2,9),true,(330181/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 23,[117,
    17,
    109],⟨areaIndex (1,2,5),true,(75337/250000)⟩⟩,
    .regular ⟨.polynomial 24,[118,
    122,
    21],⟨areaIndex (1,4,5),true,(4877/15625)⟩⟩,
    .regular ⟨.polynomial 25,[115,
    16,
    93],⟨areaIndex (1,4,8),true,(71449/250000)⟩⟩,
    .regular ⟨.polynomial 26,[120,
    19,
    93],⟨areaIndex (1,5,7),true,(75337/250000)⟩⟩,
    .regular ⟨.polynomial 27,[112,
    17,
    95],⟨areaIndex (2,4,8),true,(71449/250000)⟩⟩,
    .regular ⟨.polynomial 28,[96,
    23,
    94],⟨areaIndex (4,6,8),true,(28941/100000)⟩⟩,
    .regular ⟨.polynomial 29,[12,
    142,
    153,
    8,
    151],⟨areaIndex (0,4,6),true,(50839/500000)⟩⟩,
    .regular ⟨.polynomial 1,[11,
    98,
    139,
    110,
    94],⟨areaIndex (0,4,9),true,(166843/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,9),true,(166843/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(50839/500000)⟩,
    ⟨areaIndex (4,6,8),true,(28941/100000)⟩,
    ⟨areaIndex (2,4,8),true,(71449/250000)⟩,
    ⟨areaIndex (1,5,7),true,(75337/250000)⟩,
    ⟨areaIndex (1,4,8),true,(71449/250000)⟩,
    ⟨areaIndex (1,4,5),true,(4877/15625)⟩,
    ⟨areaIndex (1,2,5),true,(75337/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 3,[38,
    108,
    134,
    113,
    114],⟨areaIndex (1,3,8),true,(48697/500000)⟩⟩,
    .regular ⟨.polynomial 4,[135,
    103,
    38,
    109,
    115],⟨areaIndex (1,7,8),true,(93117/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[131,
    91,
    7,
    127,
    132],⟨areaIndex (1,6,8),true,(16461/125000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    105,
    40,
    109,
    129],⟨areaIndex (4,5,7),true,(66791/500000)⟩⟩,
    .regular ⟨.polynomial 31,[39,
    103,
    7,
    115,
    116],⟨areaIndex (2,4,9),true,(50093/500000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [22,
    156] ⟨areaIndex (0,1,3),true,(128003/1000000)⟩,
    .support 8 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [13,
    136] ⟨areaIndex (1,2,4),true,(147673/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [12,
    119] ⟨areaIndex (1,3,4),true,(10519/62500)⟩]
def state12 : List Endpoint := [⟨areaIndex (1,3,4),true,(10519/62500)⟩,
    ⟨areaIndex (1,2,4),true,(147673/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(128003/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(50093/500000)⟩,
    ⟨areaIndex (4,5,7),true,(66791/500000)⟩,
    ⟨areaIndex (1,6,8),true,(16461/125000)⟩,
    ⟨areaIndex (1,7,8),true,(93117/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(48697/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.support 10 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [12,
    138] ⟨areaIndex (1,4,7),true,(147673/1000000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    121] ⟨areaIndex (3,4,6),true,(2663/15625)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [13,
    122] ⟨areaIndex (2,3,4),true,(10519/62500)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[176,
    140,
    12,
    175,
    27,
    148,
    14],⟨areaIndex (2,6,8),true,(11631/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[177,
    141,
    13,
    176,
    27,
    32,
    7],⟨areaIndex (2,6,9),true,(14723/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[178,
    142,
    14,
    177,
    26,
    12,
    126],⟨areaIndex (3,6,8),true,(188063/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[179,
    143,
    15,
    178,
    26,
    37,
    125],⟨areaIndex (3,6,9),true,(143503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[180,
    144,
    16,
    179,
    24,
    13,
    117],⟨areaIndex (6,7,8),true,(185019/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (6,7,8),true,(185019/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(143503/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(188063/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(14723/100000)⟩,
    ⟨areaIndex (2,6,8),true,(11631/62500)⟩,
    ⟨areaIndex (2,3,4),true,(10519/62500)⟩,
    ⟨areaIndex (3,4,6),true,(2663/15625)⟩,
    ⟨areaIndex (1,4,7),true,(147673/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[181,
    145,
    17,
    180,
    24,
    35,
    116],⟨areaIndex (6,7,9),true,(17819/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[178,
    35,
    160,
    181,
    167,
    23,
    121],⟨areaIndex (4,5,6),true,(31703/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[178,
    135,
    164,
    177,
    29,
    138,
    14],⟨areaIndex (4,6,7),true,(128549/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[179,
    136,
    165,
    178,
    19,
    14,
    123],⟨areaIndex (4,6,9),true,(103781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[176,
    130,
    166,
    175,
    186,
    159,
    27],⟨areaIndex (1,2,6),true,(2307/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[177,
    131,
    167,
    176,
    184,
    155,
    25],⟨areaIndex (1,6,7),true,(2307/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[169,
    121,
    162,
    22,
    16,
    14,
    21],⟨areaIndex (1,3,9),true,(111281/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[135,
    122,
    130,
    134,
    15,
    28],⟨areaIndex (1,4,9),true,(1569/15625)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,4,9),true,(1569/15625)⟩,
    ⟨areaIndex (1,3,9),true,(111281/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(2307/20000)⟩,
    ⟨areaIndex (1,2,6),true,(2307/20000)⟩,
    ⟨areaIndex (4,6,9),true,(103781/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(128549/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(31703/250000)⟩,
    ⟨areaIndex (6,7,9),true,(17819/125000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[136,
    123,
    131,
    135,
    13,
    27],⟨areaIndex (2,4,9),true,(1569/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[94,
    122,
    124,
    5,
    18,
    4,
    162],⟨areaIndex (1,2,9),true,(53163/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[95,
    123,
    125,
    6,
    17,
    4,
    24],⟨areaIndex (1,7,9),true,(53201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[128,
    123,
    126,
    127,
    156,
    5,
    24],⟨areaIndex (1,6,9),true,(102081/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[192,
    171,
    0],⟨areaIndex (0,1,9),true,(288081/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[188,
    173,
    17],⟨areaIndex (0,2,8),true,(5814/15625)⟩⟩,
    .regular ⟨.polynomial 15,[189,
    173,
    17],⟨areaIndex (0,2,9),true,(33323/100000)⟩⟩,
    .regular ⟨.polynomial 16,[32,
    186,
    21],⟨areaIndex (0,3,4),true,(36511/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,4),true,(36511/100000)⟩,
    ⟨areaIndex (0,2,9),true,(33323/100000)⟩,
    ⟨areaIndex (0,2,8),true,(5814/15625)⟩,
    ⟨areaIndex (0,1,9),true,(288081/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(102081/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(53201/500000)⟩,
    ⟨areaIndex (1,2,9),true,(53163/500000)⟩,
    ⟨areaIndex (2,4,9),true,(1569/15625)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 17,[187,
    176,
    18],⟨areaIndex (0,3,8),true,(374063/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[188,
    176,
    18],⟨areaIndex (0,3,9),true,(329503/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[35,
    179,
    15],⟨areaIndex (0,4,7),true,(323227/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[175,
    35,
    134],⟨areaIndex (0,4,8),true,(352843/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[181,
    180,
    20],⟨areaIndex (0,7,8),true,(371019/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[182,
    180,
    20],⟨areaIndex (0,7,9),true,(41069/125000)⟩⟩,
    .regular ⟨.polynomial 23,[163,
    17,
    155],⟨areaIndex (1,2,5),true,(6027/20000)⟩⟩,
    .regular ⟨.polynomial 24,[164,
    168,
    21],⟨areaIndex (1,4,5),true,(78203/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,4,5),true,(78203/250000)⟩,
    ⟨areaIndex (1,2,5),true,(6027/20000)⟩,
    ⟨areaIndex (0,7,9),true,(41069/125000)⟩,
    ⟨areaIndex (0,7,8),true,(371019/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(352843/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(323227/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(329503/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(374063/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 25,[161,
    16,
    139],⟨areaIndex (1,4,8),true,(17901/62500)⟩⟩,
    .regular ⟨.polynomial 26,[166,
    19,
    139],⟨areaIndex (1,5,7),true,(6027/20000)⟩⟩,
    .regular ⟨.polynomial 27,[158,
    17,
    141],⟨areaIndex (2,4,8),true,(17901/62500)⟩⟩,
    .regular ⟨.polynomial 29,[11,
    187,
    198,
    7,
    196],⟨areaIndex (0,4,6),true,(20477/200000)⟩⟩,
    .regular ⟨.polynomial 1,[10,
    143,
    184,
    155,
    139],⟨areaIndex (0,4,9),true,(41879/250000)⟩⟩,
    .regular ⟨.polynomial 32,[37,
    151,
    5,
    158,
    171],⟨areaIndex (3,4,5),true,(68189/500000)⟩⟩,
    .regular ⟨.polynomial 3,[38,
    154,
    180,
    159,
    160],⟨areaIndex (1,3,8),true,(97621/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[181,
    149,
    38,
    155,
    161],⟨areaIndex (1,7,8),true,(46559/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,7,8),true,(46559/500000)⟩,
    ⟨areaIndex (1,3,8),true,(97621/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(68189/500000)⟩,
    ⟨areaIndex (0,4,9),true,(41879/250000)⟩,
    ⟨areaIndex (0,4,6),true,(20477/200000)⟩,
    ⟨areaIndex (2,4,8),true,(17901/62500)⟩,
    ⟨areaIndex (1,5,7),true,(6027/20000)⟩,
    ⟨areaIndex (1,4,8),true,(17901/62500)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 30,[177,
    137,
    7,
    173,
    178],⟨areaIndex (1,6,8),true,(131799/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    151,
    40,
    155,
    175],⟨areaIndex (4,5,7),true,(26767/200000)⟩⟩,
    .regular ⟨.polynomial 31,[39,
    149,
    7,
    161,
    162],⟨areaIndex (2,4,9),true,(50277/500000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [22,
    202] ⟨areaIndex (0,1,3),true,(16003/125000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [11,
    164] ⟨areaIndex (1,3,4),true,(168669/1000000)⟩,
    .support 10 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [11,
    183] ⟨areaIndex (1,4,7),true,(73837/500000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [11,
    166] ⟨areaIndex (2,3,4),true,(168669/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[220,
    184,
    11,
    219,
    25,
    192,
    12],⟨areaIndex (2,6,8),true,(186909/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,6,8),true,(186909/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(168669/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(73837/500000)⟩,
    ⟨areaIndex (1,3,4),true,(168669/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(16003/125000)⟩,
    ⟨areaIndex (2,4,9),true,(50277/500000)⟩,
    ⟨areaIndex (4,5,7),true,(26767/200000)⟩,
    ⟨areaIndex (1,6,8),true,(131799/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[221,
    185,
    12,
    220,
    25,
    30,
    5],⟨areaIndex (2,6,9),true,(7403/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[222,
    186,
    13,
    221,
    24,
    10,
    170],⟨areaIndex (3,6,8),true,(18861/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[223,
    187,
    14,
    222,
    24,
    35,
    169],⟨areaIndex (3,6,9),true,(144003/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[224,
    188,
    15,
    223,
    22,
    11,
    161],⟨areaIndex (6,7,8),true,(46323/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[225,
    189,
    16,
    224,
    22,
    33,
    160],⟨areaIndex (6,7,9),true,(142747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[222,
    33,
    204,
    225,
    211,
    21,
    165],⟨areaIndex (4,5,6),true,(126917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[222,
    179,
    208,
    221,
    30,
    7,
    16],⟨areaIndex (3,4,6),true,(171107/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[223,
    180,
    209,
    222,
    28,
    183,
    13],⟨areaIndex (4,6,7),true,(25813/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,7),true,(25813/200000)⟩,
    ⟨areaIndex (3,4,6),true,(171107/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(126917/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(142747/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(46323/250000)⟩,
    ⟨areaIndex (3,6,9),true,(144003/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(18861/100000)⟩,
    ⟨areaIndex (2,6,9),true,(7403/50000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[224,
    181,
    210,
    223,
    19,
    13,
    168],⟨areaIndex (4,6,9),true,(103919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[212,
    164,
    205,
    20,
    13,
    12,
    18],⟨areaIndex (1,3,9),true,(111499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[178,
    165,
    173,
    177,
    13,
    25],⟨areaIndex (1,4,9),true,(50317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[179,
    166,
    174,
    178,
    12,
    24],⟨areaIndex (2,4,9),true,(50317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[137,
    165,
    167,
    3,
    14,
    46,
    20],⟨areaIndex (1,7,9),true,(106403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[170,
    165,
    168,
    169,
    198,
    47,
    20],⟨areaIndex (1,6,9),true,(102097/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[234,
    213,
    0],⟨areaIndex (0,1,9),true,(288097/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[230,
    215,
    15],⟨areaIndex (0,2,8),true,(372909/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,8),true,(372909/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(288097/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(102097/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(106403/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(50317/500000)⟩,
    ⟨areaIndex (1,4,9),true,(50317/500000)⟩,
    ⟨areaIndex (1,3,9),true,(111499/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(103919/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 15,[231,
    215,
    15],⟨areaIndex (0,2,9),true,(16703/50000)⟩⟩,
    .regular ⟨.polynomial 16,[29,
    228,
    10],⟨areaIndex (0,3,4),true,(91623/250000)⟩⟩,
    .regular ⟨.polynomial 17,[229,
    218,
    16],⟨areaIndex (0,3,8),true,(37461/100000)⟩⟩,
    .regular ⟨.polynomial 18,[230,
    218,
    16],⟨areaIndex (0,3,9),true,(330003/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[32,
    221,
    12],⟨areaIndex (0,4,7),true,(6489/20000)⟩⟩,
    .regular ⟨.polynomial 20,[217,
    32,
    176],⟨areaIndex (0,4,8),true,(88379/250000)⟩⟩,
    .regular ⟨.polynomial 21,[223,
    222,
    18],⟨areaIndex (0,7,8),true,(92823/250000)⟩⟩,
    .regular ⟨.polynomial 22,[224,
    222,
    18],⟨areaIndex (0,7,9),true,(328747/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,7,9),true,(328747/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(92823/250000)⟩,
    ⟨areaIndex (0,4,8),true,(88379/250000)⟩,
    ⟨areaIndex (0,4,7),true,(6489/20000)⟩,
    ⟨areaIndex (0,3,9),true,(330003/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(37461/100000)⟩,
    ⟨areaIndex (0,3,4),true,(91623/250000)⟩,
    ⟨areaIndex (0,2,9),true,(16703/50000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 24,[205,
    209,
    18],⟨areaIndex (1,4,5),true,(312917/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[202,
    14,
    180],⟨areaIndex (1,4,8),true,(143317/500000)⟩⟩,
    .regular ⟨.polynomial 27,[198,
    14,
    181],⟨areaIndex (2,4,8),true,(143317/500000)⟩⟩,
    .regular ⟨.polynomial 29,[9,
    227,
    238,
    5,
    236],⟨areaIndex (0,4,6),true,(51339/500000)⟩⟩,
    .regular ⟨.polynomial 1,[8,
    183,
    224,
    195,
    179],⟨areaIndex (0,4,9),true,(33543/200000)⟩⟩,
    .regular ⟨.polynomial 32,[32,
    191,
    4,
    198,
    211],⟨areaIndex (3,4,5),true,(136461/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[33,
    194,
    220,
    199,
    200],⟨areaIndex (1,3,8),true,(97701/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[216,
    176,
    5,
    212,
    217],⟨areaIndex (1,6,8),true,(65919/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,8),true,(65919/500000)⟩,
    ⟨areaIndex (1,3,8),true,(97701/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(136461/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(33543/200000)⟩,
    ⟨areaIndex (0,4,6),true,(51339/500000)⟩,
    ⟨areaIndex (2,4,8),true,(143317/500000)⟩,
    ⟨areaIndex (1,4,8),true,(143317/500000)⟩,
    ⟨areaIndex (1,4,5),true,(312917/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 5,[7,
    190,
    34,
    194,
    214],⟨areaIndex (4,5,7),true,(66937/500000)⟩⟩,
    .regular ⟨.polynomial 31,[34,
    188,
    6,
    200,
    201],⟨areaIndex (2,4,9),true,(100683/1000000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [19,
    241] ⟨areaIndex (0,1,3),true,(128031/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [9,
    203] ⟨areaIndex (1,3,4),true,(168797/1000000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [9,
    204] ⟨areaIndex (2,3,4),true,(168797/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[258,
    222,
    9,
    257,
    21,
    230,
    10],⟨areaIndex (2,6,8),true,(93557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[259,
    223,
    10,
    258,
    21,
    68,
    4],⟨areaIndex (2,6,9),true,(148303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[260,
    224,
    11,
    259,
    20,
    8,
    208],⟨areaIndex (3,6,8),true,(188767/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,6,8),true,(188767/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(148303/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(93557/500000)⟩,
    ⟨areaIndex (2,3,4),true,(168797/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(168797/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(128031/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(100683/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(66937/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[261,
    225,
    12,
    260,
    20,
    30,
    207],⟨areaIndex (3,6,9),true,(72081/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[262,
    226,
    13,
    261,
    18,
    49,
    199],⟨areaIndex (6,7,8),true,(185347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[263,
    227,
    14,
    262,
    18,
    29,
    198],⟨areaIndex (6,7,9),true,(71397/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[260,
    29,
    242,
    263,
    249,
    18,
    203],⟨areaIndex (4,5,6),true,(126933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[260,
    217,
    246,
    259,
    26,
    7,
    14],⟨areaIndex (3,4,6),true,(171369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[261,
    218,
    247,
    260,
    24,
    221,
    12],⟨areaIndex (4,6,7),true,(129233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[249,
    201,
    242,
    17,
    11,
    10,
    15],⟨areaIndex (1,3,9),true,(4463/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[215,
    202,
    210,
    214,
    11,
    21],⟨areaIndex (1,4,9),true,(100711/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,4,9),true,(100711/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(4463/40000)⟩,
    ⟨areaIndex (4,6,7),true,(129233/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(171369/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(126933/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(71397/500000)⟩,
    ⟨areaIndex (6,7,8),true,(185347/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(72081/500000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[216,
    203,
    211,
    215,
    11,
    21],⟨areaIndex (2,4,9),true,(100711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[206,
    201,
    204,
    205,
    234,
    83,
    17],⟨areaIndex (1,6,9),true,(102103/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[270,
    249,
    0],⟨areaIndex (0,1,9),true,(288103/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[266,
    251,
    13],⟨areaIndex (0,2,8),true,(186557/500000)⟩⟩,
    .regular ⟨.polynomial 15,[267,
    251,
    13],⟨areaIndex (0,2,9),true,(334303/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    264,
    8],⟨areaIndex (0,3,4),true,(367047/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[265,
    254,
    14],⟨areaIndex (0,3,8),true,(374767/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[266,
    254,
    14],⟨areaIndex (0,3,9),true,(165081/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,9),true,(165081/500000)⟩,
    ⟨areaIndex (0,3,8),true,(374767/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(367047/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(334303/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(186557/500000)⟩,
    ⟨areaIndex (0,1,9),true,(288103/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(102103/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(100711/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 19,[28,
    257,
    10],⟨areaIndex (0,4,7),true,(324911/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[253,
    28,
    212],⟨areaIndex (0,4,8),true,(70743/200000)⟩⟩,
    .regular ⟨.polynomial 21,[259,
    258,
    16],⟨areaIndex (0,7,8),true,(371347/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[260,
    258,
    16],⟨areaIndex (0,7,9),true,(164397/500000)⟩⟩,
    .regular ⟨.polynomial 24,[241,
    245,
    16],⟨areaIndex (1,4,5),true,(312933/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[238,
    13,
    216],⟨areaIndex (1,4,8),true,(286711/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[234,
    13,
    217],⟨areaIndex (2,4,8),true,(286711/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[9,
    263,
    274,
    5,
    272],⟨areaIndex (0,4,6),true,(51393/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,4,6),true,(51393/500000)⟩,
    ⟨areaIndex (2,4,8),true,(286711/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(286711/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(312933/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(164397/500000)⟩,
    ⟨areaIndex (0,7,8),true,(371347/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(70743/200000)⟩,
    ⟨areaIndex (0,4,7),true,(324911/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 1,[8,
    219,
    260,
    231,
    215],⟨areaIndex (0,4,9),true,(83889/500000)⟩⟩,
    .regular ⟨.polynomial 32,[29,
    227,
    4,
    234,
    247],⟨areaIndex (3,4,5),true,(136483/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[30,
    230,
    256,
    235,
    236],⟨areaIndex (1,3,8),true,(1527/15625)⟩⟩,
    .regular ⟨.polynomial 30,[252,
    212,
    5,
    248,
    253],⟨areaIndex (1,6,8),true,(32963/250000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    226,
    70,
    230,
    250],⟨areaIndex (4,5,7),true,(3347/25000)⟩⟩,
    .regular ⟨.polynomial 31,[32,
    224,
    6,
    236,
    237],⟨areaIndex (2,4,9),true,(12591/125000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [19,
    277] ⟨areaIndex (0,1,3),true,(128033/1000000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [9,
    239] ⟨areaIndex (1,3,4),true,(84421/500000)⟩]
def state27 : List Endpoint := [⟨areaIndex (1,3,4),true,(84421/500000)⟩,
    ⟨areaIndex (0,1,3),true,(128033/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(12591/125000)⟩,
    ⟨areaIndex (4,5,7),true,(3347/25000)⟩,
    ⟨areaIndex (1,6,8),true,(32963/250000)⟩,
    ⟨areaIndex (1,3,8),true,(1527/15625)⟩,
    ⟨areaIndex (3,4,5),true,(136483/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(83889/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [9,
    240] ⟨areaIndex (2,3,4),true,(84421/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[294,
    258,
    9,
    293,
    21,
    266,
    10],⟨areaIndex (2,6,8),true,(18717/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[295,
    259,
    10,
    294,
    21,
    104,
    4],⟨areaIndex (2,6,9),true,(148379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[296,
    260,
    11,
    295,
    20,
    8,
    244],⟨areaIndex (3,6,8),true,(37763/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[297,
    261,
    12,
    296,
    20,
    29,
    243],⟨areaIndex (3,6,9),true,(28843/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[298,
    262,
    13,
    297,
    18,
    85,
    235],⟨areaIndex (6,7,8),true,(185357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[299,
    263,
    14,
    298,
    18,
    65,
    234],⟨areaIndex (6,7,9),true,(142807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[296,
    29,
    278,
    299,
    285,
    18,
    239],⟨areaIndex (4,5,6),true,(15867/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,6),true,(15867/125000)⟩,
    ⟨areaIndex (6,7,9),true,(142807/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(185357/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28843/200000)⟩,
    ⟨areaIndex (3,6,8),true,(37763/200000)⟩,
    ⟨areaIndex (2,6,9),true,(148379/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(18717/100000)⟩,
    ⟨areaIndex (2,3,4),true,(84421/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[296,
    253,
    282,
    295,
    26,
    7,
    14],⟨areaIndex (3,4,6),true,(34293/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[297,
    254,
    283,
    296,
    24,
    257,
    12],⟨areaIndex (4,6,7),true,(25859/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[285,
    237,
    278,
    17,
    11,
    10,
    15],⟨areaIndex (1,3,9),true,(111601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[251,
    238,
    246,
    250,
    11,
    21],⟨areaIndex (1,4,9),true,(50369/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[252,
    239,
    247,
    251,
    11,
    21],⟨areaIndex (2,4,9),true,(50369/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[242,
    237,
    240,
    241,
    270,
    119,
    17],⟨areaIndex (1,6,9),true,(20421/200000)⟩⟩,
    .regular ⟨.polynomial 13,[306,
    285,
    0],⟨areaIndex (0,1,9),true,(57621/200000)⟩⟩,
    .regular ⟨.polynomial 14,[302,
    287,
    13],⟨areaIndex (0,2,8),true,(37317/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,8),true,(37317/100000)⟩,
    ⟨areaIndex (0,1,9),true,(57621/200000)⟩,
    ⟨areaIndex (1,6,9),true,(20421/200000)⟩,
    ⟨areaIndex (2,4,9),true,(50369/500000)⟩,
    ⟨areaIndex (1,4,9),true,(50369/500000)⟩,
    ⟨areaIndex (1,3,9),true,(111601/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(25859/200000)⟩,
    ⟨areaIndex (3,4,6),true,(34293/200000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 15,[303,
    287,
    13],⟨areaIndex (0,2,9),true,(334379/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    300,
    8],⟨areaIndex (0,3,4),true,(367251/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[301,
    290,
    14],⟨areaIndex (0,3,8),true,(74963/200000)⟩⟩,
    .regular ⟨.polynomial 18,[302,
    290,
    14],⟨areaIndex (0,3,9),true,(66043/200000)⟩⟩,
    .regular ⟨.polynomial 19,[28,
    293,
    10],⟨areaIndex (0,4,7),true,(325081/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[289,
    28,
    248],⟨areaIndex (0,4,8),true,(176889/500000)⟩⟩,
    .regular ⟨.polynomial 21,[295,
    294,
    16],⟨areaIndex (0,7,8),true,(371357/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[296,
    294,
    16],⟨areaIndex (0,7,9),true,(328807/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,7,9),true,(328807/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(371357/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(176889/500000)⟩,
    ⟨areaIndex (0,4,7),true,(325081/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(66043/200000)⟩,
    ⟨areaIndex (0,3,8),true,(74963/200000)⟩,
    ⟨areaIndex (0,3,4),true,(367251/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(334379/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 24,[277,
    281,
    16],⟨areaIndex (1,4,5),true,(39117/125000)⟩⟩,
    .regular ⟨.polynomial 25,[274,
    13,
    252],⟨areaIndex (1,4,8),true,(143369/500000)⟩⟩,
    .regular ⟨.polynomial 27,[270,
    13,
    253],⟨areaIndex (2,4,8),true,(143369/500000)⟩⟩,
    .regular ⟨.polynomial 29,[9,
    299,
    310,
    5,
    308],⟨areaIndex (0,4,6),true,(12853/125000)⟩⟩,
    .regular ⟨.polynomial 1,[8,
    255,
    296,
    267,
    251],⟨areaIndex (0,4,9),true,(167799/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[29,
    263,
    4,
    270,
    283],⟨areaIndex (3,4,5),true,(13649/100000)⟩⟩,
    .regular ⟨.polynomial 3,[30,
    266,
    292,
    271,
    272],⟨areaIndex (1,3,8),true,(48869/500000)⟩⟩,
    .regular ⟨.polynomial 30,[288,
    248,
    5,
    284,
    289],⟨areaIndex (1,6,8),true,(8241/62500)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,6,8),true,(8241/62500)⟩,
    ⟨areaIndex (1,3,8),true,(48869/500000)⟩,
    ⟨areaIndex (3,4,5),true,(13649/100000)⟩,
    ⟨areaIndex (0,4,9),true,(167799/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(12853/125000)⟩,
    ⟨areaIndex (2,4,8),true,(143369/500000)⟩,
    ⟨areaIndex (1,4,8),true,(143369/500000)⟩,
    ⟨areaIndex (1,4,5),true,(39117/125000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 5,[7,
    262,
    106,
    266,
    286],⟨areaIndex (4,5,7),true,(133881/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[32,
    260,
    6,
    272,
    273],⟨areaIndex (2,4,9),true,(12593/125000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [19,
    313] ⟨areaIndex (0,1,3),true,(64017/500000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [9,
    275] ⟨areaIndex (1,3,4),true,(84429/500000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [9,
    276] ⟨areaIndex (2,3,4),true,(84429/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[330,
    294,
    9,
    329,
    21,
    302,
    10],⟨areaIndex (2,6,8),true,(187187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[331,
    295,
    10,
    330,
    21,
    140,
    4],⟨areaIndex (2,6,9),true,(37101/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[332,
    296,
    11,
    331,
    20,
    8,
    280],⟨areaIndex (3,6,8),true,(18883/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,8),true,(18883/100000)⟩,
    ⟨areaIndex (2,6,9),true,(37101/250000)⟩,
    ⟨areaIndex (2,6,8),true,(187187/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(84429/500000)⟩,
    ⟨areaIndex (1,3,4),true,(84429/500000)⟩,
    ⟨areaIndex (0,1,3),true,(64017/500000)⟩,
    ⟨areaIndex (2,4,9),true,(12593/125000)⟩,
    ⟨areaIndex (4,5,7),true,(133881/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[333,
    297,
    12,
    332,
    20,
    29,
    279],⟨areaIndex (3,6,9),true,(18029/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[334,
    298,
    13,
    333,
    18,
    121,
    271],⟨areaIndex (6,7,8),true,(185359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[335,
    299,
    14,
    334,
    18,
    101,
    270],⟨areaIndex (6,7,9),true,(14281/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[331,
    288,
    317,
    330,
    25,
    6,
    13],⟨areaIndex (3,4,6),true,(171499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[332,
    289,
    318,
    331,
    23,
    292,
    11],⟨areaIndex (4,6,7),true,(64659/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[320,
    272,
    313,
    16,
    10,
    9,
    14],⟨areaIndex (1,3,9),true,(111611/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[286,
    273,
    281,
    285,
    10,
    20],⟨areaIndex (1,4,9),true,(100747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[287,
    274,
    282,
    286,
    10,
    20],⟨areaIndex (2,4,9),true,(100747/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,9),true,(100747/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(100747/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(111611/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(64659/500000)⟩,
    ⟨areaIndex (3,4,6),true,(171499/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(14281/100000)⟩,
    ⟨areaIndex (6,7,8),true,(185359/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(18029/125000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,1,6,true⟩,[277,
    272,
    275,
    276,
    305,
    154,
    16],⟨areaIndex (1,6,9),true,(51053/500000)⟩⟩,
    .regular ⟨.polynomial 13,[341,
    320,
    0],⟨areaIndex (0,1,9),true,(144053/500000)⟩⟩,
    .regular ⟨.polynomial 14,[337,
    322,
    12],⟨areaIndex (0,2,8),true,(373187/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[338,
    322,
    12],⟨areaIndex (0,2,9),true,(83601/250000)⟩⟩,
    .regular ⟨.polynomial 16,[24,
    335,
    8],⟨areaIndex (0,3,4),true,(367323/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[336,
    325,
    13],⟨areaIndex (0,3,8),true,(37483/100000)⟩⟩,
    .regular ⟨.polynomial 18,[337,
    325,
    13],⟨areaIndex (0,3,9),true,(41279/125000)⟩⟩,
    .regular ⟨.polynomial 19,[27,
    328,
    10],⟨areaIndex (0,4,7),true,(162571/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,7),true,(162571/500000)⟩,
    ⟨areaIndex (0,3,9),true,(41279/125000)⟩,
    ⟨areaIndex (0,3,8),true,(37483/100000)⟩,
    ⟨areaIndex (0,3,4),true,(367323/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(83601/250000)⟩,
    ⟨areaIndex (0,2,8),true,(373187/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(144053/500000)⟩,
    ⟨areaIndex (1,6,9),true,(51053/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 20,[324,
    27,
    283],⟨areaIndex (0,4,8),true,(353799/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[330,
    329,
    15],⟨areaIndex (0,7,8),true,(371359/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[331,
    329,
    15],⟨areaIndex (0,7,9),true,(32881/100000)⟩⟩,
    .regular ⟨.polynomial 25,[308,
    12,
    286],⟨areaIndex (1,4,8),true,(286747/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[304,
    12,
    287],⟨areaIndex (2,4,8),true,(286747/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    333,
    344,
    4,
    342],⟨areaIndex (0,4,6),true,(102837/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[7,
    289,
    330,
    301,
    285],⟨areaIndex (0,4,9),true,(83903/500000)⟩⟩,
    .regular ⟨.polynomial 32,[27,
    297,
    38,
    304,
    317],⟨areaIndex (3,4,5),true,(34123/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,5),true,(34123/250000)⟩,
    ⟨areaIndex (0,4,9),true,(83903/500000)⟩,
    ⟨areaIndex (0,4,6),true,(102837/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(286747/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(286747/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(32881/100000)⟩,
    ⟨areaIndex (0,7,8),true,(371359/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(353799/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 3,[28,
    300,
    326,
    305,
    306],⟨areaIndex (1,3,8),true,(48871/500000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    292,
    4,
    304,
    305],⟨areaIndex (2,4,9),true,(100749/1000000)⟩⟩,
    .support 7 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [16,
    345] ⟨areaIndex (0,1,3),true,(25607/200000)⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [7,
    307] ⟨areaIndex (1,3,4),true,(5277/31250)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [7,
    308] ⟨areaIndex (2,3,4),true,(5277/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[362,
    326,
    7,
    361,
    18,
    334,
    8],⟨areaIndex (2,6,8),true,(23399/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[363,
    327,
    8,
    362,
    18,
    172,
    4],⟨areaIndex (2,6,9),true,(37103/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[364,
    328,
    9,
    363,
    17,
    6,
    312],⟨areaIndex (3,6,8),true,(47209/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,8),true,(47209/250000)⟩,
    ⟨areaIndex (2,6,9),true,(37103/250000)⟩,
    ⟨areaIndex (2,6,8),true,(23399/125000)⟩,
    ⟨areaIndex (2,3,4),true,(5277/31250)⟩,
    ⟨areaIndex (1,3,4),true,(5277/31250)⟩,
    ⟨areaIndex (0,1,3),true,(25607/200000)⟩,
    ⟨areaIndex (2,4,9),true,(100749/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(48871/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[365,
    329,
    10,
    364,
    17,
    26,
    311],⟨areaIndex (3,6,9),true,(72119/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[366,
    330,
    11,
    365,
    15,
    153,
    303],⟨areaIndex (6,7,8),true,(2317/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[367,
    331,
    12,
    366,
    15,
    133,
    302],⟨areaIndex (6,7,9),true,(142811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[363,
    320,
    349,
    362,
    22,
    6,
    11],⟨areaIndex (3,4,6),true,(171511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[364,
    321,
    350,
    363,
    20,
    324,
    43],⟨areaIndex (4,6,7),true,(64663/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[352,
    304,
    345,
    14,
    10,
    9,
    12],⟨areaIndex (1,3,9),true,(22323/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[318,
    305,
    313,
    317,
    10,
    18],⟨areaIndex (1,4,9),true,(100751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[319,
    306,
    314,
    318,
    10,
    18],⟨areaIndex (2,4,9),true,(100751/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,9),true,(100751/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(100751/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(22323/200000)⟩,
    ⟨areaIndex (4,6,7),true,(64663/500000)⟩,
    ⟨areaIndex (3,4,6),true,(171511/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(142811/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(2317/12500)⟩,
    ⟨areaIndex (3,6,9),true,(72119/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 14,[367,
    352,
    10],⟨areaIndex (0,2,8),true,(46649/125000)⟩⟩,
    .regular ⟨.polynomial 15,[368,
    352,
    10],⟨areaIndex (0,2,9),true,(83603/250000)⟩⟩,
    .regular ⟨.polynomial 16,[20,
    365,
    6],⟨areaIndex (0,3,4),true,(91837/250000)⟩⟩,
    .regular ⟨.polynomial 17,[366,
    355,
    11],⟨areaIndex (0,3,8),true,(93709/250000)⟩⟩,
    .regular ⟨.polynomial 18,[367,
    355,
    11],⟨areaIndex (0,3,9),true,(165119/500000)⟩⟩,
    .regular ⟨.polynomial 19,[23,
    358,
    8],⟨areaIndex (0,4,7),true,(325163/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[354,
    23,
    313],⟨areaIndex (0,4,8),true,(176903/500000)⟩⟩,
    .regular ⟨.polynomial 21,[360,
    359,
    13],⟨areaIndex (0,7,8),true,(2321/6250)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,7,8),true,(2321/6250)⟩,
    ⟨areaIndex (0,4,8),true,(176903/500000)⟩,
    ⟨areaIndex (0,4,7),true,(325163/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(165119/500000)⟩,
    ⟨areaIndex (0,3,8),true,(93709/250000)⟩,
    ⟨areaIndex (0,3,4),true,(91837/250000)⟩,
    ⟨areaIndex (0,2,9),true,(83603/250000)⟩,
    ⟨areaIndex (0,2,8),true,(46649/125000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 22,[361,
    359,
    13],⟨areaIndex (0,7,9),true,(328811/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[338,
    10,
    316],⟨areaIndex (1,4,8),true,(286751/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[334,
    10,
    317],⟨areaIndex (2,4,8),true,(286751/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    363,
    374,
    4,
    372],⟨areaIndex (0,4,6),true,(51421/500000)⟩⟩,
    .regular ⟨.polynomial 1,[7,
    319,
    360,
    331,
    315],⟨areaIndex (0,4,9),true,(2622/15625)⟩⟩,
    .regular ⟨.polynomial 3,[25,
    329,
    355,
    334,
    335],⟨areaIndex (1,3,8),true,(97743/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    321,
    4,
    333,
    334],⟨areaIndex (1,4,9),true,(6297/62500)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    322,
    4,
    334,
    335],⟨areaIndex (2,4,9),true,(6297/62500)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,4,9),true,(6297/62500)⟩,
    ⟨areaIndex (1,4,9),true,(6297/62500)⟩,
    ⟨areaIndex (1,3,8),true,(97743/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(2622/15625)⟩,
    ⟨areaIndex (0,4,6),true,(51421/500000)⟩,
    ⟨areaIndex (2,4,8),true,(286751/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(286751/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(328811/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [6,
    336] ⟨areaIndex (1,3,4),true,(84433/500000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [6,
    337] ⟨areaIndex (2,3,4),true,(84433/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[391,
    355,
    6,
    390,
    17,
    363,
    7],⟨areaIndex (2,6,8),true,(187193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[392,
    356,
    7,
    391,
    17,
    201,
    3],⟨areaIndex (2,6,9),true,(29683/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[393,
    357,
    8,
    392,
    16,
    6,
    341],⟨areaIndex (3,6,8),true,(188837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[394,
    358,
    9,
    393,
    16,
    23,
    340],⟨areaIndex (3,6,9),true,(144241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[395,
    359,
    10,
    394,
    13,
    161,
    330],⟨areaIndex (6,7,9),true,(35703/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[391,
    348,
    377,
    390,
    20,
    5,
    39],⟨areaIndex (3,4,6),true,(34303/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,6),true,(34303/200000)⟩,
    ⟨areaIndex (6,7,9),true,(35703/250000)⟩,
    ⟨areaIndex (3,6,9),true,(144241/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(188837/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(29683/200000)⟩,
    ⟨areaIndex (2,6,8),true,(187193/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(84433/500000)⟩,
    ⟨areaIndex (1,3,4),true,(84433/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[392,
    349,
    378,
    391,
    18,
    352,
    71],⟨areaIndex (4,6,7),true,(129329/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[380,
    332,
    373,
    12,
    38,
    8,
    11],⟨areaIndex (1,3,9),true,(1744/15625)⟩⟩,
    .regular ⟨.polynomial 14,[393,
    378,
    7],⟨areaIndex (0,2,8),true,(373193/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[394,
    378,
    7],⟨areaIndex (0,2,9),true,(66883/200000)⟩⟩,
    .regular ⟨.polynomial 16,[16,
    391,
    4],⟨areaIndex (0,3,4),true,(367357/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[392,
    381,
    8],⟨areaIndex (0,3,8),true,(374837/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[393,
    381,
    8],⟨areaIndex (0,3,9),true,(330241/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    384,
    6],⟨areaIndex (0,4,7),true,(325171/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,7),true,(325171/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(330241/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(374837/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(367357/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(66883/200000)⟩,
    ⟨areaIndex (0,2,8),true,(373193/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(1744/15625)⟩,
    ⟨areaIndex (4,6,7),true,(129329/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 20,[380,
    19,
    339],⟨areaIndex (0,4,8),true,(22113/62500)⟩⟩,
    .regular ⟨.polynomial 22,[386,
    384,
    10],⟨areaIndex (0,7,9),true,(82203/250000)⟩⟩,
    .regular ⟨.polynomial 25,[363,
    19,
    341],⟨areaIndex (1,4,8),true,(8961/31250)⟩⟩,
    .regular ⟨.polynomial 27,[359,
    19,
    342],⟨areaIndex (2,4,8),true,(8961/31250)⟩⟩,
    .regular ⟨.polynomial 29,[7,
    388,
    399,
    3,
    397],⟨areaIndex (0,4,6),true,(102843/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    344,
    385,
    356,
    340],⟨areaIndex (0,4,9),true,(167809/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[21,
    352,
    93,
    359,
    372],⟨areaIndex (3,4,5),true,(136493/1000000)⟩⟩,
    .support 9 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [4,
    359] ⟨areaIndex (1,3,4),true,(168867/1000000)⟩]
def state42 : List Endpoint := [⟨areaIndex (1,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(136493/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(167809/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(102843/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
    ⟨areaIndex (1,4,8),true,(8961/31250)⟩,
    ⟨areaIndex (0,7,9),true,(82203/250000)⟩,
    ⟨areaIndex (0,4,8),true,(22113/62500)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    360] ⟨areaIndex (2,3,4),true,(168867/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[414,
    378,
    4,
    413,
    14,
    386,
    5],⟨areaIndex (2,6,8),true,(93597/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[415,
    379,
    5,
    414,
    14,
    224,
    26],⟨areaIndex (2,6,9),true,(2319/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[416,
    380,
    6,
    415,
    13,
    29,
    364],⟨areaIndex (3,6,8),true,(94419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[412,
    369,
    398,
    411,
    15,
    3,
    5],⟨areaIndex (3,4,6),true,(171517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[413,
    370,
    399,
    412,
    13,
    373,
    92],⟨areaIndex (4,6,7),true,(12933/100000)⟩⟩,
    .regular ⟨.polynomial 14,[413,
    398,
    4],⟨areaIndex (0,2,8),true,(186597/500000)⟩⟩,
    .regular ⟨.polynomial 15,[414,
    398,
    4],⟨areaIndex (0,2,9),true,(20901/62500)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,9),true,(20901/62500)⟩,
    ⟨areaIndex (0,2,8),true,(186597/500000)⟩,
    ⟨areaIndex (4,6,7),true,(12933/100000)⟩,
    ⟨areaIndex (3,4,6),true,(171517/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(94419/500000)⟩,
    ⟨areaIndex (2,6,9),true,(2319/15625)⟩,
    ⟨areaIndex (2,6,8),true,(93597/500000)⟩,
    ⟨areaIndex (2,3,4),true,(168867/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 16,[11,
    411,
    3],⟨areaIndex (0,3,4),true,(1148/3125)⟩⟩,
    .regular ⟨.polynomial 17,[412,
    401,
    5],⟨areaIndex (0,3,8),true,(187419/500000)⟩⟩,
    .regular ⟨.polynomial 20,[398,
    12,
    357],⟨areaIndex (0,4,8),true,(353809/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[2,
    403,
    414,
    0,
    412],⟨areaIndex (0,4,6),true,(25711/250000)⟩⟩,
    .regular ⟨.polynomial 3,[12,
    368,
    394,
    373,
    374],⟨areaIndex (1,3,8),true,(6109/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[426,
    390,
    1,
    425,
    22,
    27,
    372],⟨areaIndex (3,6,9),true,(72121/500000)⟩⟩,
    .regular ⟨.polynomial 16,[2,
    417,
    9],⟨areaIndex (0,3,4),true,(367361/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[418,
    406,
    1],⟨areaIndex (0,3,9),true,(165121/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,9),true,(165121/500000)⟩,
    ⟨areaIndex (0,3,4),true,(367361/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(72121/500000)⟩,
    ⟨areaIndex (1,3,8),true,(6109/62500)⟩,
    ⟨areaIndex (0,4,6),true,(25711/250000)⟩,
    ⟨areaIndex (0,4,8),true,(353809/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(187419/500000)⟩,
    ⟨areaIndex (0,3,4),true,(1148/3125)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 19,[4,
    409,
    10],⟨areaIndex (0,4,7),true,(162587/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,4,7),true,(162587/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def bounds : List Endpoint := state45

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage16Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed70 S ht hg hbox hs,
      seed69 S ht hg hbox hs,
      seed68 S ht hg hbox hs,
      seed67 S ht hg hbox hs,
      seed66 S ht hg hbox hs,
      seed65 S ht hg hbox hs,
      seed64 S ht hg hbox hs,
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
      clause29_holds S hs,
      clause30_holds S hs,
      clause31_holds S hs,
      clause32_holds S hs,
      clause33_holds S hs,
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
  have h26 := replayFast_sound hs S.domain.area_vars hc h25 checked25
  have h27 := replayFast_sound hs S.domain.area_vars hc h26 checked26
  have h28 := replayFast_sound hs S.domain.area_vars hc h27 checked27
  have h29 := replayFast_sound hs S.domain.area_vars hc h28 checked28
  have h30 := replayFast_sound hs S.domain.area_vars hc h29 checked29
  have h31 := replayFast_sound hs S.domain.area_vars hc h30 checked30
  have h32 := replayFast_sound hs S.domain.area_vars hc h31 checked31
  have h33 := replayFast_sound hs S.domain.area_vars hc h32 checked32
  have h34 := replayFast_sound hs S.domain.area_vars hc h33 checked33
  have h35 := replayFast_sound hs S.domain.area_vars hc h34 checked34
  have h36 := replayFast_sound hs S.domain.area_vars hc h35 checked35
  have h37 := replayFast_sound hs S.domain.area_vars hc h36 checked36
  have h38 := replayFast_sound hs S.domain.area_vars hc h37 checked37
  have h39 := replayFast_sound hs S.domain.area_vars hc h38 checked38
  have h40 := replayFast_sound hs S.domain.area_vars hc h39 checked39
  have h41 := replayFast_sound hs S.domain.area_vars hc h40 checked40
  have h42 := replayFast_sound hs S.domain.area_vars hc h41 checked41
  have h43 := replayFast_sound hs S.domain.area_vars hc h42 checked42
  have h44 := replayFast_sound hs S.domain.area_vars hc h43 checked43
  have h45 := replayFast_sound hs S.domain.area_vars hc h44 checked44
  have h46 := replayFast_sound hs S.domain.area_vars hc h45 checked45
  exact h46

theorem bound256 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound579 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound600 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound603 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound617 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,8),true,(46559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound627 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound668 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound847 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(39117/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound908 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound911 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound988 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(2321/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1005 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,9),true,(6297/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1026 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1044 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(82203/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1046 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1057 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1058 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1077 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(186597/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1078 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(20901/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1080 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(187419/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1084 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,6),true,(25711/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1085 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,8),true,(6109/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1094 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(367361/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1095 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(165121/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1096 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(162587/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Areas
