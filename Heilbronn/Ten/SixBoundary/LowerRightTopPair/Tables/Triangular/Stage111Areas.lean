module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage110Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage111Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 111 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage111Areas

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
local notation "facts" => Context40.facts

theorem previous110 (hg : AllHold (SFact.Holds W) Context40.given) :
    AllHold (SFact.Holds W) Context40.given := by
  have hn : Context40.given.all (Context40.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(650983661/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (650983661/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(615561729327/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (615561729327/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(190159429/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (190159429/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(15171/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound16 S ht (previous110 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(338435580121/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (338435580121/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(779818795167/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (779818795167/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound20 S ht (previous110 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(154809/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound24 S ht (previous110 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),false,(375074576433/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,9) true false [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12])] (375074576433/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(112579/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound30 S ht (previous110 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(830229/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (830229/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(68268887689/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (68268887689/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(720961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (720961/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(720961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (720961/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(315491/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound84 S ht (previous110 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(887983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (887983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(19501/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound86 S ht (previous110 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(19253/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound92 S ht (previous110 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(103971/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (103971/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(307291/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound100 S ht (previous110 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(85059/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound102 S ht (previous110 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(887983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (887983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(145587/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,9) false false [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1])] (145587/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(19501/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound110 S ht (previous110 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(13523/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound122 S ht (previous110 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),false,(41485252661/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,5) true false [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3])] (41485252661/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(109245877423/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (109245877423/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(19471/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage110Areas.bound156 S ht (previous110 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(568665385793/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (568665385793/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(257991916871/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (257991916871/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(150657684099/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (150657684099/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(340083430537/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (340083430537/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hbox : Box.Holds Stage111Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(340083430537/1000000000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(150657684099/500000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(257991916871/500000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(568665385793/1000000000000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(19471/200000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(109245877423/250000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),false,(41485252661/50000000000)⟩,
    ⟨areaIndex (2,3,4),true,(13523/100000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(19501/62500)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(145587/200000)⟩,
    ⟨areaIndex (1,4,8),false,(887983/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(85059/250000)⟩,
    ⟨areaIndex (1,4,7),true,(307291/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(103971/200000)⟩,
    ⟨areaIndex (1,3,8),true,(19253/200000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(19501/62500)⟩,
    ⟨areaIndex (1,3,4),false,(887983/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(315491/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(720961/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(720961/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(68268887689/100000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(830229/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(112579/1000000)⟩,
    ⟨areaIndex (0,2,9),false,(375074576433/500000000000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(154809/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(779818795167/1000000000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),false,(338435580121/500000000000)⟩,
    ⟨areaIndex (0,2,3),true,(15171/50000)⟩,
    ⟨areaIndex (0,1,8),false,(190159429/250000000)⟩,
    ⟨areaIndex (0,1,7),false,(615561729327/1000000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(650983661/1000000000)⟩]

def relation0 : Relation := .fan (3,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,3,4,7⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def terms5 : SignedPoly := [((1),[(1,3,4),
    (0,1,3)]),
    ((-1023/1000),[(1,3,4)]),
    ((1023/1000),[(0,3,4)])]
def clause5 : Clause := [(terms5.index facts).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms6 : SignedPoly := [((-1),[(3,4,8),
    (2,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(2,4,8)])]
def clause6 : Clause := [(terms6.index facts).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms7 : SignedPoly := [((1),[(3,4,8),
    (3,7,8)]),
    ((1023/1000),[(3,4,8)]),
    ((1023/1000),[(4,7,8)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation8 : Relation := .affine (0,2,3,6)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,2,5,6)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,2,6,7)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,3,4,6)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,3,5,6)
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

def relation15 : Relation := .affine (1,5,6,8)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨8,1,3,4,5⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨2,0,4,5,8⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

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
    clause17]

def steps0 : List Step := [.regular ⟨.polynomial 0,[9,
    0,
    4],⟨areaIndex (3,4,9),false,(5156/15625)⟩⟩,
    .regular ⟨.polynomial 1,[62,
    21,
    58,
    23,
    63],⟨areaIndex (2,4,7),true,(100191/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[65,
    12,
    56,
    21,
    52],⟨areaIndex (2,3,4),true,(139337/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[39,
    13,
    36,
    16,
    40],⟨areaIndex (3,5,8),true,(21623/200000)⟩⟩,
    .regular ⟨.polynomial 4,[42,
    10,
    38,
    14,
    15],⟨areaIndex (1,3,8),true,(97223/1000000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [43,
    73] ⟨areaIndex (0,3,4),true,(114729/1000000)⟩,
    .support 6 ⟨areaIndex (3,4,8),areaIndex (2,3,8),areaIndex (2,4,8),(1023/1000)⟩ [16,
    24] ⟨areaIndex (2,4,8),true,(79911/500000)⟩,
    .support 7 ⟨areaIndex (3,4,8),areaIndex (3,7,8),areaIndex (4,7,8),(1023/1000)⟩ [17,
    12] ⟨areaIndex (4,7,8),true,(196823/1000000)⟩]
def state0 : List Endpoint := [⟨areaIndex (4,7,8),true,(196823/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(79911/500000)⟩,
    ⟨areaIndex (0,3,4),true,(114729/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(97223/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(21623/200000)⟩,
    ⟨areaIndex (2,3,4),true,(139337/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(100191/1000000)⟩,
    ⟨areaIndex (3,4,9),false,(5156/15625)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[76,
    43,
    59,
    74,
    65,
    47,
    28],⟨areaIndex (2,6,7),true,(61973/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,8,true⟩,[77,
    44,
    60,
    75,
    57,
    38,
    19],⟨areaIndex (4,6,8),true,(38723/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,5,8,true⟩,[78,
    45,
    61,
    76,
    57,
    35,
    6],⟨areaIndex (5,6,8),true,(7903/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[76,
    35,
    57,
    77,
    5,
    49,
    23],⟨areaIndex (3,4,6),true,(129897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[77,
    36,
    58,
    78,
    65,
    48,
    20],⟨areaIndex (3,5,6),true,(126089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,2,3,false⟩,[77,
    36,
    58,
    79,
    76,
    56,
    32],⟨areaIndex (2,3,6),true,(118727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,9),6,3,5,true⟩,[69,
    28,
    58,
    72,
    66,
    35,
    21],⟨areaIndex (3,5,6),false,(715707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[57,
    31,
    46,
    55,
    82,
    74,
    64],⟨areaIndex (0,5,6),true,(120511/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6),true,(120511/1000000)⟩,
    ⟨areaIndex (3,5,6),false,(715707/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(118727/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(126089/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(129897/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(7903/62500)⟩,
    ⟨areaIndex (4,6,8),true,(38723/250000)⟩,
    ⟨areaIndex (2,6,7),true,(61973/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[57,
    31,
    42,
    56,
    46,
    14,
    19],⟨areaIndex (4,6,7),true,(121569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,3,4,true⟩,[45,
    7,
    40,
    48,
    54,
    27],⟨areaIndex (3,4,6),false,(672763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,4,5,true⟩,[46,
    8,
    41,
    49,
    50,
    19],⟨areaIndex (4,5,6),false,(223291/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,4,9,false⟩,[47,
    9,
    42,
    50,
    46,
    19],⟨areaIndex (4,6,9),false,(14143/25000)⟩⟩,
    .regular ⟨.polynomial 8,[71,
    78,
    6],⟨areaIndex (0,2,3),true,(304727/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[5,
    79,
    36],⟨areaIndex (0,2,5),true,(306511/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[80,
    68,
    13],⟨areaIndex (0,2,7),true,(154973/500000)⟩⟩,
    .regular ⟨.polynomial 11,[54,
    58,
    11],⟨areaIndex (1,3,4),true,(315897/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,4),true,(315897/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(154973/500000)⟩,
    ⟨areaIndex (0,2,5),true,(306511/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(304727/1000000)⟩,
    ⟨areaIndex (4,6,9),false,(14143/25000)⟩,
    ⟨areaIndex (4,5,6),false,(223291/500000)⟩,
    ⟨areaIndex (3,4,6),false,(672763/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(121569/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 12,[50,
    59,
    11],⟨areaIndex (1,3,5),true,(312089/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[56,
    49,
    8],⟨areaIndex (1,4,7),true,(307569/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[57,
    49,
    16],⟨areaIndex (1,4,8),true,(85223/250000)⟩⟩,
    .regular ⟨.polynomial 15,[53,
    50,
    16],⟨areaIndex (1,5,8),true,(4882/15625)⟩⟩,
    .regular ⟨.polynomial 1,[89,
    48,
    5,
    25,
    90],⟨areaIndex (2,4,7),true,(102137/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    39,
    23,
    48,
    79],⟨areaIndex (2,3,4),true,(35041/250000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    32,
    2,
    40,
    58],⟨areaIndex (3,5,8),true,(108351/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    37,
    65,
    41,
    42],⟨areaIndex (1,3,8),true,(97289/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,8),true,(97289/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(108351/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(35041/250000)⟩,
    ⟨areaIndex (2,4,7),true,(102137/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(4882/15625)⟩,
    ⟨areaIndex (1,4,8),true,(85223/250000)⟩,
    ⟨areaIndex (1,4,7),true,(307569/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(312089/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.support 5 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [8,
    100] ⟨areaIndex (0,3,4),true,(28719/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[101,
    68,
    84,
    99,
    10,
    72,
    53],⟨areaIndex (2,6,7),true,(123993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,8,true⟩,[102,
    69,
    85,
    100,
    82,
    7,
    44],⟨areaIndex (4,6,8),true,(77493/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,5,8,true⟩,[103,
    70,
    86,
    101,
    82,
    7,
    4],⟨areaIndex (5,6,8),true,(126543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[101,
    60,
    82,
    102,
    3,
    12,
    48],⟨areaIndex (3,4,6),true,(6499/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[102,
    61,
    83,
    103,
    90,
    12,
    45],⟨areaIndex (3,5,6),true,(1261/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,2,3,false⟩,[102,
    61,
    83,
    104,
    17,
    81,
    57],⟨areaIndex (2,3,6),true,(59443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[81,
    55,
    70,
    79,
    106,
    17,
    88],⟨areaIndex (0,5,6),true,(120541/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,6),true,(120541/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(59443/500000)⟩,
    ⟨areaIndex (3,5,6),true,(1261/10000)⟩,
    ⟨areaIndex (3,4,6),true,(6499/50000)⟩,
    ⟨areaIndex (5,6,8),true,(126543/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77493/500000)⟩,
    ⟨areaIndex (2,6,7),true,(123993/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(28719/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[81,
    55,
    66,
    80,
    14,
    11,
    43],⟨areaIndex (4,6,7),true,(1904/15625)⟩⟩,
    .regular ⟨.polynomial 8,[92,
    99,
    2],⟨areaIndex (0,2,3),true,(152443/500000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    100,
    57],⟨areaIndex (0,2,5),true,(306541/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[101,
    89,
    9],⟨areaIndex (0,2,7),true,(309993/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[75,
    79,
    7],⟨areaIndex (1,3,4),true,(15799/50000)⟩⟩,
    .regular ⟨.polynomial 12,[71,
    80,
    7],⟨areaIndex (1,3,5),true,(3121/10000)⟩⟩,
    .regular ⟨.polynomial 13,[77,
    70,
    5],⟨areaIndex (1,4,7),true,(19241/62500)⟩⟩,
    .regular ⟨.polynomial 14,[78,
    70,
    12],⟨areaIndex (1,4,8),true,(170493/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,4,8),true,(170493/500000)⟩,
    ⟨areaIndex (1,4,7),true,(19241/62500)⟩,
    ⟨areaIndex (1,3,5),true,(3121/10000)⟩,
    ⟨areaIndex (1,3,4),true,(15799/50000)⟩,
    ⟨areaIndex (0,2,7),true,(309993/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(306541/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(152443/500000)⟩,
    ⟨areaIndex (4,6,7),true,(1904/15625)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 15,[74,
    71,
    12],⟨areaIndex (1,5,8),true,(312543/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[110,
    69,
    5,
    19,
    111],⟨areaIndex (2,4,7),true,(4101/40000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    60,
    17,
    69,
    100],⟨areaIndex (2,3,4),true,(140249/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    53,
    2,
    61,
    79],⟨areaIndex (3,5,8),true,(27097/250000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    58,
    86,
    62,
    63],⟨areaIndex (1,3,8),true,(97303/1000000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [8,
    121] ⟨areaIndex (0,3,4),true,(57453/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[122,
    89,
    105,
    120,
    10,
    93,
    74],⟨areaIndex (2,6,7),true,(123999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,8,true⟩,[123,
    90,
    106,
    121,
    103,
    7,
    65],⟨areaIndex (4,6,8),true,(154999/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8),true,(154999/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(123999/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(57453/500000)⟩,
    ⟨areaIndex (1,3,8),true,(97303/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(27097/250000)⟩,
    ⟨areaIndex (2,3,4),true,(140249/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(4101/40000)⟩,
    ⟨areaIndex (1,5,8),true,(312543/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,5,8,true⟩,[124,
    91,
    107,
    122,
    103,
    7,
    4],⟨areaIndex (5,6,8),true,(63281/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[122,
    81,
    103,
    123,
    3,
    12,
    69],⟨areaIndex (3,4,6),true,(129997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[123,
    82,
    104,
    124,
    111,
    12,
    66],⟨areaIndex (3,5,6),true,(126101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,2,3,false⟩,[123,
    82,
    104,
    125,
    17,
    102,
    78],⟨areaIndex (2,3,6),true,(59453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[102,
    76,
    91,
    100,
    127,
    17,
    109],⟨areaIndex (0,5,6),true,(24109/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[102,
    76,
    87,
    101,
    14,
    11,
    64],⟨areaIndex (4,6,7),true,(121943/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[113,
    120,
    2],⟨areaIndex (0,2,3),true,(152453/500000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    121,
    78],⟨areaIndex (0,2,5),true,(61309/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,5),true,(61309/200000)⟩,
    ⟨areaIndex (0,2,3),true,(152453/500000)⟩,
    ⟨areaIndex (4,6,7),true,(121943/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(24109/200000)⟩,
    ⟨areaIndex (2,3,6),true,(59453/500000)⟩,
    ⟨areaIndex (3,5,6),true,(126101/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(129997/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(63281/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 10,[122,
    110,
    9],⟨areaIndex (0,2,7),true,(309999/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[96,
    100,
    7],⟨areaIndex (1,3,4),true,(315997/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[92,
    101,
    7],⟨areaIndex (1,3,5),true,(312101/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[98,
    91,
    5],⟨areaIndex (1,4,7),true,(307943/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[99,
    91,
    12],⟨areaIndex (1,4,8),true,(340999/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[95,
    92,
    12],⟨areaIndex (1,5,8),true,(156281/500000)⟩⟩,
    .regular ⟨.polynomial 1,[131,
    90,
    5,
    19,
    132],⟨areaIndex (2,4,7),true,(51283/500000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    81,
    17,
    90,
    121],⟨areaIndex (2,3,4),true,(140261/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,4),true,(140261/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(51283/500000)⟩,
    ⟨areaIndex (1,5,8),true,(156281/500000)⟩,
    ⟨areaIndex (1,4,8),true,(340999/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(307943/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(312101/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(315997/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(309999/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 17,[8,
    65,
    128,
    89,
    132],⟨areaIndex (2,5,8),true,(48049/500000)⟩⟩,
    .regular ⟨.polynomial 16,[20,
    75,
    3,
    83,
    101],⟨areaIndex (3,5,8),true,(27099/250000)⟩⟩,
    .regular ⟨.polynomial 4,[8,
    80,
    108,
    84,
    85],⟨areaIndex (1,3,8),true,(48653/500000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [9,
    143] ⟨areaIndex (0,3,4),true,(114913/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[144,
    111,
    127,
    142,
    11,
    115,
    96],⟨areaIndex (2,6,7),true,(31/250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,8,true⟩,[145,
    112,
    128,
    143,
    125,
    8,
    87],⟨areaIndex (4,6,8),true,(155001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,5,8,true⟩,[146,
    113,
    129,
    144,
    125,
    8,
    4],⟨areaIndex (5,6,8),true,(63283/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[144,
    103,
    125,
    145,
    3,
    13,
    91],⟨areaIndex (3,4,6),true,(130001/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,6),true,(130001/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(63283/500000)⟩,
    ⟨areaIndex (4,6,8),true,(155001/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(31/250)⟩,
    ⟨areaIndex (0,3,4),true,(114913/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(48653/500000)⟩,
    ⟨areaIndex (3,5,8),true,(27099/250000)⟩,
    ⟨areaIndex (2,5,8),true,(48049/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[145,
    104,
    126,
    146,
    133,
    13,
    88],⟨areaIndex (3,5,6),true,(63051/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,2,3,false⟩,[145,
    104,
    126,
    147,
    18,
    124,
    100],⟨areaIndex (2,3,6),true,(29727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[124,
    98,
    113,
    122,
    149,
    18,
    131],⟨areaIndex (0,5,6),true,(60273/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[124,
    98,
    109,
    123,
    15,
    12,
    86],⟨areaIndex (4,6,7),true,(3049/25000)⟩⟩,
    .regular ⟨.polynomial 8,[135,
    142,
    2],⟨areaIndex (0,2,3),true,(76227/250000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    143,
    100],⟨areaIndex (0,2,5),true,(153273/500000)⟩⟩,
    .regular ⟨.polynomial 10,[144,
    132,
    9],⟨areaIndex (0,2,7),true,(31/100)⟩⟩,
    .regular ⟨.polynomial 11,[118,
    122,
    7],⟨areaIndex (1,3,4),true,(316001/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,3,4),true,(316001/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(31/100)⟩,
    ⟨areaIndex (0,2,5),true,(153273/500000)⟩,
    ⟨areaIndex (0,2,3),true,(76227/250000)⟩,
    ⟨areaIndex (4,6,7),true,(3049/25000)⟩,
    ⟨areaIndex (0,5,6),true,(60273/500000)⟩,
    ⟨areaIndex (2,3,6),true,(29727/250000)⟩,
    ⟨areaIndex (3,5,6),true,(63051/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 12,[114,
    123,
    7],⟨areaIndex (1,3,5),true,(156051/500000)⟩⟩,
    .regular ⟨.polynomial 13,[120,
    113,
    5],⟨areaIndex (1,4,7),true,(7699/25000)⟩⟩,
    .regular ⟨.polynomial 14,[121,
    113,
    12],⟨areaIndex (1,4,8),true,(341001/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[117,
    114,
    12],⟨areaIndex (1,5,8),true,(156283/500000)⟩⟩,
    .regular ⟨.polynomial 1,[153,
    112,
    5,
    20,
    154],⟨areaIndex (2,4,7),true,(102571/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[18,
    95,
    1,
    103,
    121],⟨areaIndex (3,5,8),true,(108397/1000000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [6,
    162] ⟨areaIndex (0,3,4),true,(57457/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[160,
    119,
    141,
    161,
    0,
    7,
    107],⟨areaIndex (3,4,6),true,(65001/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6),true,(65001/500000)⟩,
    ⟨areaIndex (0,3,4),true,(57457/500000)⟩,
    ⟨areaIndex (3,5,8),true,(108397/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(102571/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(156283/500000)⟩,
    ⟨areaIndex (1,4,8),true,(341001/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(7699/25000)⟩,
    ⟨areaIndex (1,3,5),true,(156051/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,2,3,false⟩,[160,
    119,
    141,
    162,
    11,
    139,
    115],⟨areaIndex (2,3,6),true,(118909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[138,
    112,
    123,
    137,
    7,
    4,
    100],⟨areaIndex (4,6,7),true,(121963/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[149,
    156,
    1],⟨areaIndex (0,2,3),true,(304909/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[130,
    134,
    3],⟨areaIndex (1,3,4),true,(158001/500000)⟩⟩,
    .regular ⟨.polynomial 13,[131,
    124,
    2],⟨areaIndex (1,4,7),true,(307963/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    107,
    135,
    111,
    112],⟨areaIndex (1,3,8),true,(97307/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,3,8),true,(97307/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(307963/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(158001/500000)⟩,
    ⟨areaIndex (0,2,3),true,(304909/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(121963/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(118909/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def bounds : List Endpoint := state12

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage111Coordinates.final_holds S ht hg
  have hs := Context40.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed68 S ht hg hbox hs,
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
  exact h13

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (3,4,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound246 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (2,4,8),true,(79911/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound248 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (4,7,8),true,(196823/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound283 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (3,5,6),false,(715707/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound286 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (3,4,6),false,(672763/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound287 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (4,5,6),false,(223291/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound288 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (4,6,9),false,(14143/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound405 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (2,5,8),true,(48049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound428 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (0,5,6),true,(60273/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound438 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (0,2,5),true,(153273/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound439 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (0,2,7),true,(31/100)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound441 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,3,5),true,(156051/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound443 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,4,8),true,(341001/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound444 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,5,8),true,(156283/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound449 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (3,5,8),true,(108397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound466 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (0,2,3),true,(304909/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound467 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,3,4),true,(158001/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound468 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,4,7),true,(307963/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) :
    (⟨areaIndex (1,3,8),true,(97307/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage111Areas
