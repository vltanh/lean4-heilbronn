module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage125Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage126Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 126 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage126Areas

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
local notation "facts" => Context48.facts

theorem previous125 (hg : AllHold (SFact.Holds W) Context48.given) :
    AllHold (SFact.Holds W) Context47.given := by
  have hn : Context47.given.all (Context48.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound10 S ht (previous125 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound20 S ht (previous125 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(309859/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound36 S ht (previous125 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound46 S ht (previous125 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound52 S ht (previous125 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound54 S ht (previous125 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound76 S ht (previous125 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(19457/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound84 S ht (previous125 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (20805713407/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(139603/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound164 S ht (previous125 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(1549/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound180 S ht (previous125 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound189 S ht (previous125 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound198 S ht (previous125 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound204 S ht (previous125 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (4869503823/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound209 S ht (previous125 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound213 S ht (previous125 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(16407/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound220 S ht (previous125 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given)
    (hbox : Box.Holds Stage126Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage125Areas.bound221 S ht (previous125 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (6,7,8),true,(16407/125000)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(1549/12500)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (3,4,7),true,(139603/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(19457/62500)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115201/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,7),true,(309859/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,3,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,7,8) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,2,4,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,4,6,7)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,3,6,8)
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,6,7,8)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,3,6,7)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,3,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,1,4,8,9⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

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

def steps0 : List Step := [.regular ⟨.polynomial 0,[33,
    13,
    28],⟨areaIndex (1,3,8),true,(1937/6250)⟩⟩,
    .regular ⟨.polynomial 1,[30,
    2,
    29],⟨areaIndex (1,7,8),true,(39657/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[40,
    26,
    34,
    38,
    1,
    27,
    18],⟨areaIndex (3,6,8),true,(150203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[41,
    27,
    35,
    39,
    1,
    23,
    9],⟨areaIndex (6,7,8),true,(34473/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[31,
    0,
    32,
    33,
    61,
    50,
    49],⟨areaIndex (0,4,6),true,(3651/31250)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    56,
    29],⟨areaIndex (0,2,4),true,(18927/62500)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    47,
    13],⟨areaIndex (0,4,7),true,(66021/200000)⟩⟩,
    .regular ⟨.polynomial 4,[40,
    35,
    4],⟨areaIndex (1,3,8),true,(336203/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(336203/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(66021/200000)⟩,
    ⟨areaIndex (0,2,4),true,(18927/62500)⟩,
    ⟨areaIndex (0,4,6),true,(3651/31250)⟩,
    ⟨areaIndex (6,7,8),true,(34473/250000)⟩,
    ⟨areaIndex (3,6,8),true,(150203/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(39657/125000)⟩,
    ⟨areaIndex (1,3,8),true,(1937/6250)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 5,[37,
    36,
    4],⟨areaIndex (1,7,8),true,(80973/250000)⟩⟩,
    .regular ⟨.polynomial 6,[2,
    25,
    54,
    27,
    14],⟨areaIndex (0,3,4),true,(134873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[62,
    32,
    54,
    61,
    3,
    33,
    18],⟨areaIndex (4,6,7),true,(123321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[49,
    35,
    43,
    47,
    3,
    36,
    27],⟨areaIndex (3,6,8),true,(30713/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[50,
    36,
    44,
    48,
    3,
    32,
    18],⟨areaIndex (6,7,8),true,(6937/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[48,
    34,
    41,
    49,
    70,
    7,
    58],⟨areaIndex (0,4,6),true,(119833/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    65,
    38],⟨areaIndex (0,2,4),true,(305833/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    56,
    4],⟨areaIndex (0,4,7),true,(168077/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,7),true,(168077/500000)⟩,
    ⟨areaIndex (0,2,4),true,(305833/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(119833/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(6937/50000)⟩,
    ⟨areaIndex (3,6,8),true,(30713/200000)⟩,
    ⟨areaIndex (4,6,7),true,(123321/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(134873/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(80973/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 4,[49,
    44,
    4],⟨areaIndex (1,3,8),true,(67913/200000)⟩⟩,
    .regular ⟨.polynomial 5,[46,
    45,
    4],⟨areaIndex (1,7,8),true,(16237/50000)⟩⟩,
    .regular ⟨.polynomial 7,[73,
    34,
    8,
    43,
    66],⟨areaIndex (2,3,4),true,(32123/250000)⟩⟩,
    .regular ⟨.polynomial 8,[9,
    31,
    68,
    35,
    67],⟨areaIndex (3,4,7),true,(35183/250000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    36,
    65,
    0,
    25],⟨areaIndex (0,3,4),true,(137173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[75,
    45,
    7,
    72,
    70,
    47,
    1],⟨areaIndex (3,6,7),true,(123991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[74,
    44,
    66,
    73,
    6,
    45,
    30],⟨areaIndex (4,6,7),true,(62047/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[61,
    47,
    55,
    59,
    6,
    48,
    39],⟨areaIndex (3,6,8),true,(76997/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,8),true,(76997/500000)⟩,
    ⟨areaIndex (4,6,7),true,(62047/500000)⟩,
    ⟨areaIndex (3,6,7),true,(123991/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(137173/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(35183/250000)⟩,
    ⟨areaIndex (2,3,4),true,(32123/250000)⟩,
    ⟨areaIndex (1,7,8),true,(16237/50000)⟩,
    ⟨areaIndex (1,3,8),true,(67913/200000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[62,
    48,
    56,
    60,
    6,
    44,
    30],⟨areaIndex (6,7,8),true,(138849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[62,
    47,
    55,
    61,
    59,
    6,
    44],⟨areaIndex (3,4,6),true,(7841/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[61,
    47,
    54,
    62,
    83,
    11,
    71],⟨areaIndex (0,4,6),true,(120217/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[77,
    68,
    5],⟨areaIndex (0,3,7),true,(309991/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    69,
    5],⟨areaIndex (0,4,7),true,(337311/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[61,
    62,
    3],⟨areaIndex (1,3,4),true,(9733/31250)⟩⟩,
    .regular ⟨.polynomial 4,[63,
    58,
    6],⟨areaIndex (1,3,8),true,(169997/500000)⟩⟩,
    .regular ⟨.polynomial 5,[60,
    59,
    6],⟨areaIndex (1,7,8),true,(324849/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,7,8),true,(324849/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(169997/500000)⟩,
    ⟨areaIndex (1,3,4),true,(9733/31250)⟩,
    ⟨areaIndex (0,4,7),true,(337311/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(309991/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(120217/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(7841/62500)⟩,
    ⟨areaIndex (6,7,8),true,(138849/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 7,[87,
    48,
    11,
    57,
    80],⟨areaIndex (2,3,4),true,(32199/250000)⟩⟩,
    .regular ⟨.polynomial 8,[12,
    45,
    5,
    49,
    81],⟨areaIndex (3,4,7),true,(4409/31250)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    50,
    79,
    0,
    39],⟨areaIndex (0,3,4),true,(13763/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[89,
    59,
    8,
    86,
    7,
    61,
    1],⟨areaIndex (3,6,7),true,(7753/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[88,
    58,
    80,
    87,
    7,
    59,
    44],⟨areaIndex (4,6,7),true,(62121/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[75,
    61,
    69,
    73,
    6,
    62,
    53],⟨areaIndex (3,6,8),true,(154049/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[76,
    62,
    70,
    74,
    6,
    58,
    44],⟨areaIndex (6,7,8),true,(138863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[76,
    61,
    69,
    75,
    9,
    6,
    58],⟨areaIndex (3,4,6),true,(125513/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,6),true,(125513/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(138863/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(154049/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(62121/500000)⟩,
    ⟨areaIndex (3,6,7),true,(7753/62500)⟩,
    ⟨areaIndex (0,3,4),true,(13763/100000)⟩,
    ⟨areaIndex (3,4,7),true,(4409/31250)⟩,
    ⟨areaIndex (2,3,4),true,(32199/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[67,
    1,
    68,
    69,
    97,
    11,
    85],⟨areaIndex (0,4,6),true,(120301/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[91,
    82,
    5],⟨areaIndex (0,3,7),true,(9689/31250)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    83,
    5],⟨areaIndex (0,4,7),true,(337543/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[75,
    76,
    3],⟨areaIndex (1,3,4),true,(311513/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[77,
    72,
    6],⟨areaIndex (1,3,8),true,(340049/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[74,
    73,
    6],⟨areaIndex (1,7,8),true,(324863/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[101,
    62,
    11,
    71,
    94],⟨areaIndex (2,3,4),true,(128857/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[12,
    59,
    5,
    63,
    95],⟨areaIndex (3,4,7),true,(141171/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,7),true,(141171/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(128857/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(324863/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(340049/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(311513/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(337543/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(9689/31250)⟩,
    ⟨areaIndex (0,4,6),true,(120301/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 6,[5,
    64,
    93,
    0,
    53],⟨areaIndex (0,3,4),true,(137723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[103,
    73,
    8,
    100,
    7,
    75,
    1],⟨areaIndex (3,6,7),true,(24813/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[102,
    72,
    94,
    101,
    7,
    73,
    58],⟨areaIndex (4,6,7),true,(7767/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[89,
    75,
    83,
    87,
    6,
    76,
    67],⟨areaIndex (3,6,8),true,(19257/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[90,
    76,
    84,
    88,
    6,
    72,
    58],⟨areaIndex (6,7,8),true,(8679/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[90,
    75,
    83,
    89,
    9,
    6,
    72],⟨areaIndex (3,4,6),true,(125529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[81,
    1,
    82,
    83,
    111,
    11,
    99],⟨areaIndex (0,4,6),true,(120327/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[105,
    96,
    5],⟨areaIndex (0,3,7),true,(62013/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,7),true,(62013/200000)⟩,
    ⟨areaIndex (0,4,6),true,(120327/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(125529/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(8679/62500)⟩,
    ⟨areaIndex (3,6,8),true,(19257/125000)⟩,
    ⟨areaIndex (4,6,7),true,(7767/62500)⟩,
    ⟨areaIndex (3,6,7),true,(24813/200000)⟩,
    ⟨areaIndex (0,3,4),true,(137723/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 3,[1,
    97,
    5],⟨areaIndex (0,4,7),true,(337599/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[89,
    90,
    3],⟨areaIndex (1,3,4),true,(311529/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[91,
    86,
    6],⟨areaIndex (1,3,8),true,(42507/125000)⟩⟩,
    .regular ⟨.polynomial 5,[88,
    87,
    6],⟨areaIndex (1,7,8),true,(5076/15625)⟩⟩,
    .regular ⟨.polynomial 8,[11,
    72,
    4,
    76,
    77],⟨areaIndex (0,3,8),true,(172927/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[12,
    73,
    5,
    77,
    109],⟨areaIndex (3,4,7),true,(14119/100000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    78,
    107,
    0,
    67],⟨areaIndex (0,3,4),true,(68873/500000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    105,
    2,
    106,
    102],⟨areaIndex (0,3,5),true,(93793/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,5),true,(93793/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(68873/500000)⟩,
    ⟨areaIndex (3,4,7),true,(14119/100000)⟩,
    ⟨areaIndex (0,3,8),true,(172927/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(5076/15625)⟩,
    ⟨areaIndex (1,3,8),true,(42507/125000)⟩,
    ⟨areaIndex (1,3,4),true,(311529/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(337599/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 12,[6,
    74,
    5,
    78,
    79],⟨areaIndex (1,3,9),true,(29057/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[119,
    89,
    10,
    116,
    9,
    91,
    3],⟨areaIndex (3,6,7),true,(124069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[118,
    88,
    110,
    117,
    9,
    89,
    74],⟨areaIndex (4,6,7),true,(124279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[105,
    91,
    99,
    103,
    8,
    92,
    83],⟨areaIndex (3,6,8),true,(154057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[106,
    92,
    100,
    104,
    8,
    88,
    74],⟨areaIndex (6,7,8),true,(27773/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[100,
    2,
    98,
    101,
    4,
    83,
    80],⟨areaIndex (3,6,9),true,(96231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[97,
    1,
    98,
    99,
    127,
    13,
    115],⟨areaIndex (0,4,6),true,(120333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[86,
    75,
    81,
    85,
    7,
    118,
    113],⟨areaIndex (0,5,9),true,(93141/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,9),true,(93141/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(120333/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(96231/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(27773/200000)⟩,
    ⟨areaIndex (3,6,8),true,(154057/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124279/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(124069/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(29057/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[87,
    76,
    82,
    86,
    122,
    1,
    112],⟨areaIndex (0,6,9),true,(783/8000)⟩⟩,
    .regular ⟨.polynomial 9,[123,
    114,
    7],⟨areaIndex (0,3,7),true,(310069/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    115,
    7],⟨areaIndex (0,4,7),true,(84403/250000)⟩⟩,
    .regular ⟨.polynomial 4,[108,
    103,
    7],⟨areaIndex (1,3,8),true,(340057/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[105,
    104,
    7],⟨areaIndex (1,7,8),true,(64973/200000)⟩⟩,
    .regular ⟨.polynomial 8,[14,
    89,
    3,
    93,
    125],⟨areaIndex (3,4,7),true,(28239/200000)⟩⟩,
    .regular ⟨.polynomial 6,[3,
    94,
    123,
    0,
    83],⟨areaIndex (0,3,4),true,(137751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[133,
    103,
    8,
    130,
    5,
    105,
    1],⟨areaIndex (3,6,7),true,(12407/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,7),true,(12407/100000)⟩,
    ⟨areaIndex (0,3,4),true,(137751/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(28239/200000)⟩,
    ⟨areaIndex (1,7,8),true,(64973/200000)⟩,
    ⟨areaIndex (1,3,8),true,(340057/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(84403/250000)⟩,
    ⟨areaIndex (0,3,7),true,(310069/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(783/8000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[132,
    102,
    124,
    131,
    5,
    103,
    88],⟨areaIndex (4,6,7),true,(124281/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[108,
    12,
    109,
    110,
    138,
    6,
    126],⟨areaIndex (0,4,6),true,(60167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[97,
    86,
    92,
    96,
    2,
    1,
    13],⟨areaIndex (6,7,9),true,(63373/500000)⟩⟩,
    .regular ⟨.polynomial 9,[133,
    124,
    3],⟨areaIndex (0,3,7),true,(31007/100000)⟩⟩,
    .regular ⟨.polynomial 3,[2,
    125,
    3],⟨areaIndex (0,4,7),true,(67523/200000)⟩⟩,
    .regular ⟨.polynomial 8,[6,
    97,
    1,
    101,
    102],⟨areaIndex (0,3,8),true,(86467/500000)⟩⟩,
    .regular ⟨.polynomial 8,[7,
    98,
    2,
    102,
    134],⟨areaIndex (3,4,7),true,(35299/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,4,true⟩,[114,
    18,
    115,
    116,
    144,
    2,
    132],⟨areaIndex (0,4,6),true,(24067/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,6),true,(24067/200000)⟩,
    ⟨areaIndex (3,4,7),true,(35299/250000)⟩,
    ⟨areaIndex (0,3,8),true,(86467/500000)⟩,
    ⟨areaIndex (0,4,7),true,(67523/200000)⟩,
    ⟨areaIndex (0,3,7),true,(31007/100000)⟩,
    ⟨areaIndex (6,7,9),true,(63373/500000)⟩,
    ⟨areaIndex (0,4,6),true,(60167/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124281/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 2,[0,
    139,
    112],⟨areaIndex (0,2,4),true,(61267/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,4),true,(61267/200000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def bounds : List Endpoint := state11

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage126Coordinates.final_holds S ht hg
  have hs := Context48.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed57 S ht hg hbox hs,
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
  exact h12

theorem bound10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound215 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound410 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (3,6,9),true,(96231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound412 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,5,9),true,(93141/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound413 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,6,9),true,(783/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound424 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (1,3,8),true,(340057/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound426 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (1,7,8),true,(64973/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound436 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (3,6,7),true,(12407/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound437 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (4,6,7),true,(124281/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound446 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (6,7,9),true,(63373/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound448 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,3,7),true,(31007/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,3,8),true,(86467/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound454 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (3,4,7),true,(35299/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound459 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context48.given) :
    (⟨areaIndex (0,2,4),true,(61267/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage126Areas
