module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage120Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 121 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Areas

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
local notation "facts" => Context45.facts

theorem previous120 (hg : AllHold (SFact.Holds W) Context45.given) :
    AllHold (SFact.Holds W) Context44.given := by
  have hn : Context44.given.all (Context45.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(306519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (306519/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(235575666863/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (235575666863/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(382593213947/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (382593213947/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(306519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (306519/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(130352973673/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (130352973673/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(111273295641/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (111273295641/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(63169/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage120Areas.bound30 S ht (previous120 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(309859/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage120Areas.bound36 S ht (previous120 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(3831/8000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (3831/8000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(158943514717/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (158943514717/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage120Areas.bound46 S ht (previous120 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(808847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (808847/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(39657/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage120Areas.bound66 S ht (previous120 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage120Areas.bound74 S ht (previous120 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(849727293/2000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (849727293/2000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(130091/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (130091/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(188341574137/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (188341574137/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(4589554609/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (4589554609/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),false,(57399757061/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,5) true false [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((1),[])] (57399757061/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(212503325841/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (212503325841/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(41869191/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (41869191/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(58071/100000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (58071/100000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(97660481091/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (97660481091/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(624268477/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (624268477/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given)
    (hbox : Box.Holds Stage121Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(624268477/1000000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(97660481091/500000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(58071/100000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(41869191/100000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(212503325841/500000000000)⟩,
    ⟨areaIndex (3,4,5),false,(57399757061/125000000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(4589554609/12500000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,7),true,(279/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(188341574137/250000000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(130091/250000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),false,(849727293/2000000000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(39657/125000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),false,(808847/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(158943514717/250000000000)⟩,
    ⟨areaIndex (0,3,7),false,(3831/8000)⟩,
    ⟨areaIndex (0,3,7),true,(309859/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(63169/500000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),false,(111273295641/250000000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(130352973673/200000000000)⟩,
    ⟨areaIndex (0,2,3),false,(306519/500000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,8),false,(382593213947/500000000000)⟩,
    ⟨areaIndex (0,1,8),true,(279/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(235575666863/500000000000)⟩,
    ⟨areaIndex (0,1,3),false,(306519/500000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨0,3,6,7,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def terms7 : SignedPoly := [((1),[(4,7,8)]),
    ((-1),[(3,7,8)]),
    ((-279/625),[])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,7,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms8 : SignedPoly := [((-1),[(0,1,3),
    (0,3,7)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(0,1,7)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((-1),[(3,4,8),
    (2,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(2,4,8)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((-1),[(3,4,8),
    (0,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation12 : Relation := .affine (0,1,6,8)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,2,3,6)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,2,6,8)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,3,6,7)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,3,7,8)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,4,6,7)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,2,5,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (1,4,5,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨7,0,1,2,3⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨3,0,1,7,8⟩
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨7,0,2,3,4⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (3,4,7,8)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨7,0,1,3,8⟩
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨8,0,2,3,4⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨0,3,4,6,7⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (0,6,7,8)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨7,0,1,2,8⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨6,0,3,4,5⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,3,5,6)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨1,0,4,6,8⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨4,3,7,8,9⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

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
    clause33,
    clause34,
    clause35,
    clause36]

def steps0 : List Step := [.regular ⟨.polynomial 0,[57,
    56,
    23],⟨areaIndex (0,4,6),false,(8911/31250)⟩⟩,
    .regular ⟨.polynomial 1,[54,
    11,
    48,
    19,
    44],⟨areaIndex (2,3,4),true,(28183/200000)⟩⟩,
    .regular ⟨.polynomial 2,[49,
    8,
    47,
    12,
    13],⟨areaIndex (0,3,8),true,(46211/200000)⟩⟩,
    .regular ⟨.polynomial 2,[50,
    9,
    48,
    13,
    46],⟨areaIndex (3,4,7),true,(154457/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[44,
    14,
    43,
    0,
    6],⟨areaIndex (0,3,4),true,(15989/100000)⟩⟩,
    .regular ⟨.polynomial 4,[51,
    40,
    2,
    41,
    49],⟨areaIndex (0,6,8),true,(26621/250000)⟩⟩,
    .regular ⟨.polynomial 5,[36,
    16,
    32,
    19,
    13],⟨areaIndex (1,3,4),true,(74469/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    10,
    32,
    17,
    19],⟨areaIndex (1,4,8),true,(199679/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,4,8),true,(199679/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(74469/500000)⟩,
    ⟨areaIndex (0,6,8),true,(26621/250000)⟩,
    ⟨areaIndex (0,3,4),true,(15989/100000)⟩,
    ⟨areaIndex (3,4,7),true,(154457/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(46211/200000)⟩,
    ⟨areaIndex (2,3,4),true,(28183/200000)⟩,
    ⟨areaIndex (0,4,6),false,(8911/31250)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 6,[1,
    11,
    33,
    18,
    30],⟨areaIndex (3,4,5),true,(12171/100000)⟩⟩,
    .regular ⟨.polynomial 7,[14],⟨areaIndex (4,7,8),true,(251079/1000000)⟩⟩,
    .support 8 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [69,
    54] ⟨areaIndex (0,1,7),true,(148397/1000000)⟩,
    .support 9 ⟨areaIndex (3,4,8),areaIndex (2,3,8),areaIndex (2,4,8),(1023/1000)⟩ [21,
    28] ⟨areaIndex (2,4,8),true,(11179/62500)⟩,
    .support 10 ⟨areaIndex (3,4,8),areaIndex (0,3,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(105607/1000000)⟩,
    .support 11 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [33,
    37] ⟨areaIndex (1,4,7),true,(68541/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[72,
    43,
    60,
    70,
    56,
    39,
    5],⟨areaIndex (4,5,6),true,(31393/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[72,
    38,
    56,
    71,
    70,
    7],⟨areaIndex (1,6,8),true,(18897/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,8),true,(18897/200000)⟩,
    ⟨areaIndex (4,5,6),true,(31393/250000)⟩,
    ⟨areaIndex (1,4,7),true,(68541/500000)⟩,
    ⟨areaIndex (0,4,8),true,(105607/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(11179/62500)⟩,
    ⟨areaIndex (0,1,7),true,(148397/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(251079/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(12171/100000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[73,
    39,
    57,
    72,
    69,
    50,
    14],⟨areaIndex (2,3,6),true,(34793/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[74,
    40,
    58,
    73,
    65,
    48,
    5],⟨areaIndex (2,6,8),true,(73331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[75,
    41,
    59,
    74,
    63,
    46,
    14],⟨areaIndex (3,6,7),true,(4623/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[70,
    34,
    57,
    69,
    59,
    35,
    23],⟨areaIndex (4,6,7),true,(123431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,3,true⟩,[64,
    1,
    56,
    66,
    72,
    39],⟨areaIndex (2,3,6),false,(356867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[58,
    21,
    57,
    59,
    81,
    54,
    53],⟨areaIndex (1,2,6),true,(58469/500000)⟩⟩,
    .regular ⟨.polynomial 12,[78,
    16,
    6],⟨areaIndex (0,1,8),true,(293969/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[69,
    73,
    6],⟨areaIndex (0,2,3),true,(81293/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,3),true,(81293/250000)⟩,
    ⟨areaIndex (0,1,8),true,(293969/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(58469/500000)⟩,
    ⟨areaIndex (2,3,6),false,(356867/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(123431/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(4623/31250)⟩,
    ⟨areaIndex (2,6,8),true,(73331/500000)⟩,
    ⟨areaIndex (2,3,6),true,(34793/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 14,[74,
    18,
    6],⟨areaIndex (0,2,8),true,(173073/500000)⟩⟩,
    .regular ⟨.polynomial 15,[71,
    61,
    6],⟨areaIndex (0,3,7),true,(20871/62500)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    23,
    31],⟨areaIndex (0,7,8),true,(36967/100000)⟩⟩,
    .regular ⟨.polynomial 17,[68,
    63,
    7],⟨areaIndex (0,4,7),true,(309431/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[49,
    6,
    43],⟨areaIndex (1,2,5),true,(151469/500000)⟩⟩,
    .regular ⟨.polynomial 19,[50,
    52,
    14],⟨areaIndex (1,4,5),true,(77893/250000)⟩⟩,
    .regular ⟨.polynomial 20,[19,
    49,
    4,
    62,
    57],⟨areaIndex (0,2,7),true,(105579/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[20,
    50,
    5,
    63,
    80],⟨areaIndex (1,3,7),true,(100781/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,7),true,(100781/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(105579/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(77893/250000)⟩,
    ⟨areaIndex (1,2,5),true,(151469/500000)⟩,
    ⟨areaIndex (0,4,7),true,(309431/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(36967/100000)⟩,
    ⟨areaIndex (0,3,7),true,(20871/62500)⟩,
    ⟨areaIndex (0,2,8),true,(173073/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 21,[91,
    38,
    29,
    0,
    76],⟨areaIndex (1,3,8),true,(102809/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[2,
    29,
    5,
    52,
    77],⟨areaIndex (2,4,7),true,(47073/500000)⟩⟩,
    .regular ⟨.polynomial 1,[10,
    44,
    29,
    52,
    77],⟨areaIndex (2,3,4),true,(33217/200000)⟩⟩,
    .regular ⟨.polynomial 23,[11,
    41,
    32,
    54,
    79],⟨areaIndex (2,3,8),true,(54011/500000)⟩⟩,
    .regular ⟨.polynomial 2,[31,
    42,
    10,
    46,
    47],⟨areaIndex (0,3,8),true,(127101/500000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    43,
    11,
    47,
    80],⟨areaIndex (3,4,7),true,(169931/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    48,
    25,
    0,
    40],⟨areaIndex (0,3,4),true,(83519/500000)⟩⟩,
    .regular ⟨.polynomial 4,[85,
    12,
    2,
    75,
    83],⟨areaIndex (0,6,8),true,(121159/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,6,8),true,(121159/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(83519/500000)⟩,
    ⟨areaIndex (3,4,7),true,(169931/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(127101/500000)⟩,
    ⟨areaIndex (2,3,8),true,(54011/500000)⟩,
    ⟨areaIndex (2,3,4),true,(33217/200000)⟩,
    ⟨areaIndex (2,4,7),true,(47073/500000)⟩,
    ⟨areaIndex (1,3,8),true,(102809/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 5,[70,
    50,
    7,
    31,
    47],⟨areaIndex (1,3,4),true,(19449/125000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    44,
    11,
    51,
    53],⟨areaIndex (1,4,8),true,(13801/62500)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    45,
    12,
    52,
    64],⟨areaIndex (3,4,5),true,(67297/500000)⟩⟩,
    .regular ⟨.polynomial 24,[13,
    33,
    29,
    46,
    65],⟨areaIndex (4,5,7),true,(120761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[102,
    73,
    90,
    100,
    86,
    14,
    1],⟨areaIndex (4,5,6),true,(33117/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[102,
    68,
    86,
    101,
    22,
    3],⟨areaIndex (1,6,8),true,(25403/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[103,
    69,
    87,
    102,
    22,
    80,
    11],⟨areaIndex (2,3,6),true,(76627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[104,
    70,
    88,
    103,
    22,
    78,
    35],⟨areaIndex (2,6,8),true,(39979/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,8),true,(39979/250000)⟩,
    ⟨areaIndex (2,3,6),true,(76627/500000)⟩,
    ⟨areaIndex (1,6,8),true,(25403/250000)⟩,
    ⟨areaIndex (4,5,6),true,(33117/250000)⟩,
    ⟨areaIndex (4,5,7),true,(120761/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(67297/500000)⟩,
    ⟨areaIndex (1,4,8),true,(13801/62500)⟩,
    ⟨areaIndex (1,3,4),true,(19449/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[105,
    71,
    89,
    104,
    22,
    16,
    10],⟨areaIndex (3,6,7),true,(40113/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[100,
    64,
    87,
    99,
    21,
    15,
    5],⟨areaIndex (4,6,7),true,(64331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[87,
    50,
    86,
    88,
    110,
    21,
    82],⟨areaIndex (1,2,6),true,(58569/500000)⟩⟩,
    .regular ⟨.polynomial 12,[107,
    11,
    5],⟨areaIndex (0,1,8),true,(315771/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[98,
    102,
    5],⟨areaIndex (0,2,3),true,(169627/500000)⟩⟩,
    .regular ⟨.polynomial 14,[103,
    13,
    5],⟨areaIndex (0,2,8),true,(14963/40000)⟩⟩,
    .regular ⟨.polynomial 15,[100,
    90,
    5],⟨areaIndex (0,3,7),true,(86613/250000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    18,
    60],⟨areaIndex (0,7,8),true,(405333/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,8),true,(405333/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(86613/250000)⟩,
    ⟨areaIndex (0,2,8),true,(14963/40000)⟩,
    ⟨areaIndex (0,2,3),true,(169627/500000)⟩,
    ⟨areaIndex (0,1,8),true,(315771/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(58569/500000)⟩,
    ⟨areaIndex (4,6,7),true,(64331/500000)⟩,
    ⟨areaIndex (3,6,7),true,(40113/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 17,[97,
    92,
    6],⟨areaIndex (0,4,7),true,(157331/500000)⟩⟩,
    .regular ⟨.polynomial 18,[78,
    6,
    72],⟨areaIndex (1,2,5),true,(151569/500000)⟩⟩,
    .regular ⟨.polynomial 19,[79,
    81,
    13],⟨areaIndex (1,4,5),true,(79617/250000)⟩⟩,
    .regular ⟨.polynomial 25,[21,
    64,
    69],⟨areaIndex (4,7,8),true,(25361/100000)⟩⟩,
    .regular ⟨.polynomial 20,[49,
    79,
    5,
    92,
    87],⟨areaIndex (0,2,7),true,(108319/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[50,
    80,
    6,
    93,
    110],⟨areaIndex (1,3,7),true,(25849/250000)⟩⟩,
    .regular ⟨.polynomial 26,[122,
    76,
    8,
    94,
    111],⟨areaIndex (1,2,8),true,(12199/125000)⟩⟩,
    .regular ⟨.polynomial 21,[122,
    69,
    26,
    1,
    107],⟨areaIndex (1,3,8),true,(109069/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,3,8),true,(109069/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(12199/125000)⟩,
    ⟨areaIndex (1,3,7),true,(25849/250000)⟩,
    ⟨areaIndex (0,2,7),true,(108319/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(25361/100000)⟩,
    ⟨areaIndex (1,4,5),true,(79617/250000)⟩,
    ⟨areaIndex (1,2,5),true,(151569/500000)⟩,
    ⟨areaIndex (0,4,7),true,(157331/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 27,[53,
    70,
    8,
    2,
    108],⟨areaIndex (1,7,8),true,(7271/62500)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    27,
    8,
    84,
    109],⟨areaIndex (2,4,7),true,(49773/500000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    76,
    27,
    30,
    109],⟨areaIndex (2,3,4),true,(177257/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    77,
    54,
    31,
    110],⟨areaIndex (2,4,8),true,(1821/10000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    74,
    31,
    87,
    112],⟨areaIndex (2,3,8),true,(28813/250000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    75,
    13,
    88,
    113],⟨areaIndex (2,7,8),true,(99753/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[31,
    106,
    116,
    13,
    114],⟨areaIndex (0,4,6),true,(23387/250000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    77,
    16,
    81,
    82],⟨areaIndex (0,3,8),true,(263983/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,8),true,(263983/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(23387/250000)⟩,
    ⟨areaIndex (2,7,8),true,(99753/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(28813/250000)⟩,
    ⟨areaIndex (2,4,8),true,(1821/10000)⟩,
    ⟨areaIndex (2,3,4),true,(177257/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(49773/500000)⟩,
    ⟨areaIndex (1,7,8),true,(7271/62500)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 2,[33,
    78,
    17,
    82,
    115],⟨areaIndex (3,4,7),true,(176469/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[16,
    83,
    60,
    0,
    75],⟨areaIndex (0,3,4),true,(85241/500000)⟩⟩,
    .regular ⟨.polynomial 4,[120,
    18,
    2,
    110,
    118],⟨areaIndex (0,6,8),true,(2031/15625)⟩⟩,
    .regular ⟨.polynomial 5,[105,
    85,
    11,
    32,
    82],⟨areaIndex (1,3,4),true,(159323/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    79,
    17,
    86,
    88],⟨areaIndex (1,4,8),true,(112881/500000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    80,
    18,
    87,
    99],⟨areaIndex (3,4,5),true,(17201/125000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    64,
    81,
    100],⟨areaIndex (4,5,7),true,(124129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[137,
    108,
    125,
    135,
    121,
    20,
    1],⟨areaIndex (4,5,6),true,(133971/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,5,6),true,(133971/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(124129/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(17201/125000)⟩,
    ⟨areaIndex (1,4,8),true,(112881/500000)⟩,
    ⟨areaIndex (1,3,4),true,(159323/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(2031/15625)⟩,
    ⟨areaIndex (0,3,4),true,(85241/500000)⟩,
    ⟨areaIndex (3,4,7),true,(176469/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[137,
    103,
    9,
    136,
    28,
    3],⟨areaIndex (1,6,8),true,(26723/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[138,
    104,
    10,
    137,
    28,
    115,
    14],⟨areaIndex (2,3,6),true,(158239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[139,
    105,
    11,
    138,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(168847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[140,
    106,
    12,
    139,
    28,
    21,
    10],⟨areaIndex (3,6,7),true,(41449/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[141,
    107,
    13,
    140,
    28,
    19,
    24],⟨areaIndex (6,7,8),true,(200477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[136,
    100,
    123,
    135,
    28,
    19,
    6],⟨areaIndex (4,6,7),true,(33437/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[130,
    2,
    122,
    132,
    12,
    29],⟨areaIndex (0,4,6),true,(94217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[124,
    87,
    123,
    125,
    147,
    29,
    119],⟨areaIndex (1,2,6),true,(117161/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,6),true,(117161/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(94217/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(33437/250000)⟩,
    ⟨areaIndex (6,7,8),true,(200477/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(41449/250000)⟩,
    ⟨areaIndex (2,6,8),true,(168847/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(158239/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(26723/250000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 12,[144,
    13,
    7],⟨areaIndex (0,1,8),true,(82469/250000)⟩⟩,
    .regular ⟨.polynomial 13,[135,
    139,
    7],⟨areaIndex (0,2,3),true,(344239/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[140,
    15,
    7],⟨areaIndex (0,2,8),true,(391831/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[137,
    127,
    7],⟨areaIndex (0,3,7),true,(87949/250000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    128,
    6],⟨areaIndex (0,4,7),true,(64193/200000)⟩⟩,
    .regular ⟨.polynomial 31,[129,
    18,
    8],⟨areaIndex (0,7,8),true,(423461/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[115,
    6,
    109],⟨areaIndex (1,2,5),true,(303161/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[116,
    118,
    15],⟨areaIndex (1,4,5),true,(319971/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,4,5),true,(319971/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(303161/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(423461/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(64193/200000)⟩,
    ⟨areaIndex (0,3,7),true,(87949/250000)⟩,
    ⟨areaIndex (0,2,8),true,(391831/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(344239/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(82469/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 25,[23,
    101,
    106],⟨areaIndex (4,7,8),true,(65037/250000)⟩⟩,
    .regular ⟨.polynomial 20,[86,
    116,
    5,
    129,
    124],⟨areaIndex (0,2,7),true,(109489/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[87,
    117,
    6,
    130,
    147],⟨areaIndex (1,3,7),true,(1633/15625)⟩⟩,
    .regular ⟨.polynomial 26,[159,
    29,
    8,
    131,
    148],⟨areaIndex (1,2,8),true,(51357/500000)⟩⟩,
    .regular ⟨.polynomial 32,[89,
    30,
    6,
    132,
    149],⟨areaIndex (1,7,8),true,(60869/500000)⟩⟩,
    .regular ⟨.polynomial 21,[160,
    107,
    29,
    2,
    145],⟨areaIndex (1,3,8),true,(27949/250000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    121,
    146],⟨areaIndex (2,4,7),true,(2567/25000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    113,
    29,
    34,
    146],⟨areaIndex (2,3,4),true,(11373/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,4),true,(11373/62500)⟩,
    ⟨areaIndex (2,4,7),true,(2567/25000)⟩,
    ⟨areaIndex (1,3,8),true,(27949/250000)⟩,
    ⟨areaIndex (1,7,8),true,(60869/500000)⟩,
    ⟨areaIndex (1,2,8),true,(51357/500000)⟩,
    ⟨areaIndex (1,3,7),true,(1633/15625)⟩,
    ⟨areaIndex (0,2,7),true,(109489/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(65037/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 28,[13,
    114,
    91,
    35,
    147],⟨areaIndex (2,4,8),true,(191093/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    111,
    33,
    124,
    149],⟨areaIndex (2,3,8),true,(118119/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    112,
    12,
    125,
    150],⟨areaIndex (2,7,8),true,(103501/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    143,
    153,
    14,
    151],⟨areaIndex (0,4,6),true,(95441/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    114,
    16,
    118,
    119],⟨areaIndex (0,3,8),true,(53649/200000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    115,
    17,
    119,
    152],⟨areaIndex (3,4,7),true,(89659/500000)⟩⟩,
    .regular ⟨.polynomial 3,[17,
    120,
    97,
    0,
    112],⟨areaIndex (0,3,4),true,(173781/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[157,
    17,
    2,
    147,
    155],⟨areaIndex (0,6,8),true,(33583/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,8),true,(33583/250000)⟩,
    ⟨areaIndex (0,3,4),true,(173781/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(89659/500000)⟩,
    ⟨areaIndex (0,3,8),true,(53649/200000)⟩,
    ⟨areaIndex (0,4,6),true,(95441/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(103501/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(118119/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(191093/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 5,[142,
    122,
    10,
    34,
    119],⟨areaIndex (1,3,4),true,(20067/125000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    116,
    17,
    123,
    125],⟨areaIndex (1,4,8),true,(226921/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    117,
    18,
    124,
    136],⟨areaIndex (3,4,5),true,(69157/500000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    101,
    118,
    137],⟨areaIndex (4,5,7),true,(31853/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[174,
    145,
    162,
    172,
    158,
    20,
    1],⟨areaIndex (4,5,6),true,(67153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[174,
    140,
    9,
    173,
    28,
    3],⟨areaIndex (1,6,8),true,(21981/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[175,
    141,
    10,
    174,
    28,
    152,
    14],⟨areaIndex (2,3,6),true,(160153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[176,
    142,
    11,
    175,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(177227/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,6,8),true,(177227/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(160153/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(21981/200000)⟩,
    ⟨areaIndex (4,5,6),true,(67153/500000)⟩,
    ⟨areaIndex (4,5,7),true,(31853/250000)⟩,
    ⟨areaIndex (3,4,5),true,(69157/500000)⟩,
    ⟨areaIndex (1,4,8),true,(226921/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(20067/125000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[177,
    143,
    12,
    176,
    28,
    21,
    10],⟨areaIndex (3,6,7),true,(21011/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[178,
    144,
    13,
    177,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(41723/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[173,
    137,
    160,
    172,
    29,
    19,
    6],⟨areaIndex (4,6,7),true,(27471/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[167,
    2,
    159,
    169,
    12,
    30],⟨areaIndex (0,4,6),true,(48041/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[161,
    124,
    160,
    162,
    184,
    29,
    156],⟨areaIndex (1,2,6),true,(117163/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[181,
    13,
    7],⟨areaIndex (0,1,8),true,(337237/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[172,
    176,
    7],⟨areaIndex (0,2,3),true,(346153/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[177,
    15,
    7],⟨areaIndex (0,2,8),true,(404559/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,8),true,(404559/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(346153/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(337237/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(117163/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(48041/500000)⟩,
    ⟨areaIndex (4,6,7),true,(27471/200000)⟩,
    ⟨areaIndex (6,7,8),true,(41723/200000)⟩,
    ⟨areaIndex (3,6,7),true,(21011/125000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 15,[174,
    164,
    7],⟨areaIndex (0,3,7),true,(44261/125000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    165,
    6],⟨areaIndex (0,4,7),true,(326437/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[166,
    18,
    8],⟨areaIndex (0,7,8),true,(435947/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[152,
    6,
    146],⟨areaIndex (1,2,5),true,(303163/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[153,
    155,
    15],⟨areaIndex (1,4,5),true,(160153/500000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    138,
    143],⟨areaIndex (4,7,8),true,(262997/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[123,
    153,
    5,
    166,
    161],⟨areaIndex (0,2,7),true,(10999/100000)⟩⟩,
    .regular ⟨.polynomial 20,[124,
    154,
    6,
    167,
    184],⟨areaIndex (1,3,7),true,(104991/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,3,7),true,(104991/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(10999/100000)⟩,
    ⟨areaIndex (4,7,8),true,(262997/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(160153/500000)⟩,
    ⟨areaIndex (1,2,5),true,(303163/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(435947/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(326437/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(44261/125000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 26,[196,
    29,
    8,
    168,
    185],⟨areaIndex (1,2,8),true,(26539/250000)⟩⟩,
    .regular ⟨.polynomial 32,[126,
    30,
    6,
    169,
    186],⟨areaIndex (1,7,8),true,(31399/250000)⟩⟩,
    .regular ⟨.polynomial 21,[197,
    144,
    29,
    2,
    182],⟨areaIndex (1,3,8),true,(56497/500000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    158,
    183],⟨areaIndex (2,4,7),true,(52291/500000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    150,
    29,
    34,
    183],⟨areaIndex (2,3,4),true,(18419/100000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    151,
    128,
    35,
    184],⟨areaIndex (2,4,8),true,(39431/200000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    148,
    33,
    161,
    186],⟨areaIndex (2,3,8),true,(119319/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    149,
    12,
    162,
    187],⟨areaIndex (2,7,8),true,(106023/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,7,8),true,(106023/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(119319/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(39431/200000)⟩,
    ⟨areaIndex (2,3,4),true,(18419/100000)⟩,
    ⟨areaIndex (2,4,7),true,(52291/500000)⟩,
    ⟨areaIndex (1,3,8),true,(56497/500000)⟩,
    ⟨areaIndex (1,7,8),true,(31399/250000)⟩,
    ⟨areaIndex (1,2,8),true,(26539/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 30,[33,
    180,
    190,
    14,
    188],⟨areaIndex (0,4,6),true,(12143/125000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    151,
    16,
    155,
    156],⟨areaIndex (0,3,8),true,(270471/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    152,
    17,
    156,
    189],⟨areaIndex (3,4,7),true,(90403/500000)⟩⟩,
    .regular ⟨.polynomial 3,[17,
    157,
    134,
    0,
    149],⟨areaIndex (0,3,4),true,(176479/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[194,
    17,
    2,
    184,
    192],⟨areaIndex (0,6,8),true,(13719/100000)⟩⟩,
    .regular ⟨.polynomial 5,[179,
    159,
    10,
    34,
    156],⟨areaIndex (1,3,4),true,(160957/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    153,
    17,
    160,
    162],⟨areaIndex (1,4,8),true,(227209/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    154,
    18,
    161,
    173],⟨areaIndex (3,4,5),true,(13849/100000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,5),true,(13849/100000)⟩,
    ⟨areaIndex (1,4,8),true,(227209/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(160957/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(13719/100000)⟩,
    ⟨areaIndex (0,3,4),true,(176479/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(90403/500000)⟩,
    ⟨areaIndex (0,3,8),true,(270471/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(12143/125000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 24,[19,
    18,
    138,
    155,
    174],⟨areaIndex (4,5,7),true,(128739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[211,
    182,
    199,
    209,
    195,
    20,
    1],⟨areaIndex (4,5,6),true,(8399/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[211,
    177,
    9,
    210,
    28,
    3],⟨areaIndex (1,6,8),true,(22283/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[212,
    178,
    10,
    211,
    28,
    189,
    14],⟨areaIndex (2,3,6),true,(160969/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[213,
    179,
    11,
    212,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(183019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[214,
    180,
    12,
    213,
    28,
    21,
    10],⟨areaIndex (3,6,7),true,(42281/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[215,
    181,
    13,
    214,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(213977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[210,
    174,
    197,
    209,
    29,
    19,
    6],⟨areaIndex (4,6,7),true,(27937/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,7),true,(27937/200000)⟩,
    ⟨areaIndex (6,7,8),true,(213977/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(42281/250000)⟩,
    ⟨areaIndex (2,6,8),true,(183019/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(160969/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(22283/200000)⟩,
    ⟨areaIndex (4,5,6),true,(8399/62500)⟩,
    ⟨areaIndex (4,5,7),true,(128739/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[204,
    2,
    196,
    206,
    12,
    30],⟨areaIndex (0,4,6),true,(24417/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[198,
    161,
    197,
    199,
    221,
    29,
    193],⟨areaIndex (1,2,6),true,(29291/250000)⟩⟩,
    .regular ⟨.polynomial 12,[218,
    13,
    7],⟨areaIndex (0,1,8),true,(68321/200000)⟩⟩,
    .regular ⟨.polynomial 13,[209,
    213,
    7],⟨areaIndex (0,2,3),true,(346969/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[214,
    15,
    7],⟨areaIndex (0,2,8),true,(413209/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[211,
    201,
    7],⟨areaIndex (0,3,7),true,(88781/250000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    202,
    6],⟨areaIndex (0,4,7),true,(330353/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[203,
    18,
    8],⟨areaIndex (0,7,8),true,(444167/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,7,8),true,(444167/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(330353/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(88781/250000)⟩,
    ⟨areaIndex (0,2,8),true,(413209/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(346969/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(68321/200000)⟩,
    ⟨areaIndex (1,2,6),true,(29291/250000)⟩,
    ⟨areaIndex (0,4,6),true,(24417/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 18,[189,
    6,
    183],⟨areaIndex (1,2,5),true,(75791/250000)⟩⟩,
    .regular ⟨.polynomial 19,[190,
    192,
    15],⟨areaIndex (1,4,5),true,(5006/15625)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    175,
    180],⟨areaIndex (4,7,8),true,(52897/200000)⟩⟩,
    .regular ⟨.polynomial 20,[160,
    190,
    5,
    203,
    198],⟨areaIndex (0,2,7),true,(110217/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[161,
    191,
    6,
    204,
    221],⟨areaIndex (1,3,7),true,(13151/125000)⟩⟩,
    .regular ⟨.polynomial 26,[233,
    29,
    8,
    205,
    222],⟨areaIndex (1,2,8),true,(10849/100000)⟩⟩,
    .regular ⟨.polynomial 32,[163,
    30,
    6,
    206,
    223],⟨areaIndex (1,7,8),true,(25631/200000)⟩⟩,
    .regular ⟨.polynomial 21,[234,
    181,
    29,
    2,
    219],⟨areaIndex (1,3,8),true,(22721/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,3,8),true,(22721/200000)⟩,
    ⟨areaIndex (1,7,8),true,(25631/200000)⟩,
    ⟨areaIndex (1,2,8),true,(10849/100000)⟩,
    ⟨areaIndex (1,3,7),true,(13151/125000)⟩,
    ⟨areaIndex (0,2,7),true,(110217/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(52897/200000)⟩,
    ⟨areaIndex (1,4,5),true,(5006/15625)⟩,
    ⟨areaIndex (1,2,5),true,(75791/250000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 22,[4,
    29,
    9,
    195,
    220],⟨areaIndex (2,4,7),true,(10577/100000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    187,
    29,
    34,
    220],⟨areaIndex (2,3,4),true,(92691/500000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    188,
    165,
    35,
    221],⟨areaIndex (2,4,8),true,(4023/20000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    185,
    33,
    198,
    223],⟨areaIndex (2,3,8),true,(11991/100000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    186,
    12,
    199,
    224],⟨areaIndex (2,7,8),true,(6729/62500)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    217,
    227,
    14,
    225],⟨areaIndex (0,4,6),true,(98429/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    188,
    16,
    192,
    193],⟨areaIndex (0,3,8),true,(271741/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    189,
    17,
    193,
    226],⟨areaIndex (3,4,7),true,(36331/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,7),true,(36331/200000)⟩,
    ⟨areaIndex (0,3,8),true,(271741/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(98429/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(6729/62500)⟩,
    ⟨areaIndex (2,3,8),true,(11991/100000)⟩,
    ⟨areaIndex (2,4,8),true,(4023/20000)⟩,
    ⟨areaIndex (2,3,4),true,(92691/500000)⟩,
    ⟨areaIndex (2,4,7),true,(10577/100000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 3,[17,
    194,
    171,
    0,
    186],⟨areaIndex (0,3,4),true,(44593/250000)⟩⟩,
    .regular ⟨.polynomial 4,[231,
    17,
    2,
    221,
    229],⟨areaIndex (0,6,8),true,(139033/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[216,
    196,
    10,
    34,
    193],⟨areaIndex (1,3,4),true,(161137/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    190,
    17,
    197,
    199],⟨areaIndex (1,4,8),true,(227293/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    191,
    18,
    198,
    210],⟨areaIndex (3,4,5),true,(69271/500000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    175,
    192,
    211],⟨areaIndex (4,5,7),true,(129399/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,5,false⟩,[248,
    219,
    236,
    246,
    232,
    20,
    1],⟨areaIndex (4,5,6),true,(134403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[248,
    214,
    9,
    247,
    28,
    3],⟨areaIndex (1,6,8),true,(56147/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,8),true,(56147/500000)⟩,
    ⟨areaIndex (4,5,6),true,(134403/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(129399/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(69271/500000)⟩,
    ⟨areaIndex (1,4,8),true,(227293/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(161137/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(139033/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(44593/250000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[249,
    215,
    10,
    248,
    28,
    226,
    14],⟨areaIndex (2,3,6),true,(32273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[250,
    216,
    11,
    249,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(11683/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[251,
    217,
    12,
    250,
    28,
    21,
    10],⟨areaIndex (3,6,7),true,(42407/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[252,
    218,
    13,
    251,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(108721/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[247,
    211,
    234,
    246,
    11,
    18,
    7],⟨areaIndex (3,4,6),true,(37727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[248,
    212,
    235,
    247,
    30,
    20,
    7],⟨areaIndex (4,6,7),true,(141187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[242,
    3,
    234,
    244,
    13,
    31],⟨areaIndex (0,4,6),true,(98797/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[255,
    13,
    7],⟨areaIndex (0,1,8),true,(344327/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,1,8),true,(344327/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(98797/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(141187/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(37727/250000)⟩,
    ⟨areaIndex (6,7,8),true,(108721/500000)⟩,
    ⟨areaIndex (3,6,7),true,(42407/250000)⟩,
    ⟨areaIndex (2,6,8),true,(11683/62500)⟩,
    ⟨areaIndex (2,3,6),true,(32273/200000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 13,[246,
    250,
    7],⟨areaIndex (0,2,3),true,(69473/200000)⟩⟩,
    .regular ⟨.polynomial 14,[251,
    15,
    7],⟨areaIndex (0,2,8),true,(418961/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[248,
    238,
    7],⟨areaIndex (0,3,7),true,(88907/250000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    239,
    5],⟨areaIndex (0,4,7),true,(41623/125000)⟩⟩,
    .regular ⟨.polynomial 31,[240,
    18,
    8],⟨areaIndex (0,7,8),true,(17979/40000)⟩⟩,
    .regular ⟨.polynomial 19,[226,
    228,
    14],⟨areaIndex (1,4,5),true,(320403/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[22,
    211,
    216],⟨areaIndex (4,7,8),true,(132667/500000)⟩⟩,
    .regular ⟨.polynomial 20,[196,
    226,
    4,
    239,
    234],⟨areaIndex (0,2,7),true,(110327/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,7),true,(110327/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(132667/500000)⟩,
    ⟨areaIndex (1,4,5),true,(320403/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(17979/40000)⟩,
    ⟨areaIndex (0,4,7),true,(41623/125000)⟩,
    ⟨areaIndex (0,3,7),true,(88907/250000)⟩,
    ⟨areaIndex (0,2,8),true,(418961/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(69473/200000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 20,[197,
    227,
    5,
    240,
    257],⟨areaIndex (1,3,7),true,(105313/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[269,
    28,
    7,
    241,
    258],⟨areaIndex (1,2,8),true,(22007/200000)⟩⟩,
    .regular ⟨.polynomial 32,[199,
    29,
    5,
    242,
    259],⟨areaIndex (1,7,8),true,(129811/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[270,
    217,
    28,
    2,
    255],⟨areaIndex (1,3,8),true,(113943/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    28,
    8,
    231,
    256],⟨areaIndex (2,4,7),true,(53259/500000)⟩⟩,
    .regular ⟨.polynomial 1,[12,
    223,
    28,
    33,
    256],⟨areaIndex (2,3,4),true,(186077/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[12,
    224,
    201,
    34,
    257],⟨areaIndex (2,4,8),true,(50943/250000)⟩⟩,
    .regular ⟨.polynomial 23,[14,
    221,
    32,
    234,
    259],⟨areaIndex (2,3,8),true,(120233/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,8),true,(120233/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(50943/250000)⟩,
    ⟨areaIndex (2,3,4),true,(186077/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(53259/500000)⟩,
    ⟨areaIndex (1,3,8),true,(113943/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(129811/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(22007/200000)⟩,
    ⟨areaIndex (1,3,7),true,(105313/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 29,[8,
    222,
    11,
    235,
    260],⟨areaIndex (2,7,8),true,(27179/250000)⟩⟩,
    .regular ⟨.polynomial 33,[263,
    26,
    255,
    20,
    216],⟨areaIndex (3,5,6),true,(93051/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    254,
    264,
    14,
    262],⟨areaIndex (0,4,6),true,(99307/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    225,
    16,
    229,
    230],⟨areaIndex (0,3,8),true,(272487/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    226,
    17,
    230,
    263],⟨areaIndex (3,4,7),true,(91077/500000)⟩⟩,
    .regular ⟨.polynomial 3,[17,
    231,
    208,
    0,
    223],⟨areaIndex (0,3,4),true,(179633/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[268,
    17,
    2,
    258,
    266],⟨areaIndex (0,6,8),true,(8763/62500)⟩⟩,
    .regular ⟨.polynomial 5,[253,
    233,
    11,
    34,
    230],⟨areaIndex (1,3,4),true,(40307/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,3,4),true,(40307/250000)⟩,
    ⟨areaIndex (0,6,8),true,(8763/62500)⟩,
    ⟨areaIndex (0,3,4),true,(179633/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(91077/500000)⟩,
    ⟨areaIndex (0,3,8),true,(272487/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(99307/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(93051/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(27179/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 6,[0,
    227,
    18,
    234,
    236],⟨areaIndex (1,4,8),true,(227323/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    228,
    19,
    235,
    247],⟨areaIndex (3,4,5),true,(433/3125)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    212,
    229,
    248],⟨areaIndex (4,5,7),true,(129767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[284,
    250,
    8,
    283,
    27,
    2],⟨areaIndex (1,6,8),true,(112837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[285,
    251,
    9,
    284,
    27,
    262,
    14],⟨areaIndex (2,3,6),true,(161581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[286,
    252,
    10,
    285,
    27,
    19,
    14],⟨areaIndex (2,6,8),true,(47379/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[287,
    253,
    11,
    286,
    27,
    21,
    9],⟨areaIndex (3,6,7),true,(169889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[288,
    254,
    12,
    287,
    26,
    20,
    24],⟨areaIndex (6,7,8),true,(219659/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (6,7,8),true,(219659/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(169889/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(47379/250000)⟩,
    ⟨areaIndex (2,3,6),true,(161581/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(112837/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(129767/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(433/3125)⟩,
    ⟨areaIndex (1,4,8),true,(227323/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[286,
    4,
    9,
    288,
    274,
    26,
    235],⟨areaIndex (4,5,6),true,(134667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[284,
    248,
    271,
    283,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(189/1250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[285,
    249,
    272,
    284,
    30,
    21,
    7],⟨areaIndex (4,6,7),true,(142149/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[279,
    4,
    271,
    281,
    13,
    31],⟨areaIndex (0,4,6),true,(3111/31250)⟩⟩,
    .regular ⟨.polynomial 12,[292,
    13,
    8],⟨areaIndex (0,1,8),true,(69209/200000)⟩⟩,
    .regular ⟨.polynomial 13,[283,
    287,
    8],⟨areaIndex (0,2,3),true,(347581/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[288,
    15,
    8],⟨areaIndex (0,2,8),true,(105681/250000)⟩⟩,
    .regular ⟨.polynomial 15,[285,
    275,
    8],⟨areaIndex (0,3,7),true,(355889/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,7),true,(355889/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(105681/250000)⟩,
    ⟨areaIndex (0,2,3),true,(347581/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(69209/200000)⟩,
    ⟨areaIndex (0,4,6),true,(3111/31250)⟩,
    ⟨areaIndex (4,6,7),true,(142149/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(189/1250)⟩,
    ⟨areaIndex (4,5,6),true,(134667/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 17,[4,
    276,
    5],⟨areaIndex (0,4,7),true,(334701/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[277,
    18,
    9],⟨areaIndex (0,7,8),true,(452867/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[263,
    271,
    24],⟨areaIndex (1,3,5),true,(279051/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[264,
    266,
    10],⟨areaIndex (1,4,5),true,(320667/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    249,
    254],⟨areaIndex (4,7,8),true,(265833/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[234,
    264,
    5,
    277,
    272],⟨areaIndex (0,2,7),true,(22077/200000)⟩⟩,
    .regular ⟨.polynomial 20,[235,
    265,
    6,
    278,
    295],⟨areaIndex (1,3,7),true,(13171/125000)⟩⟩,
    .regular ⟨.polynomial 26,[307,
    30,
    8,
    279,
    296],⟨areaIndex (1,2,8),true,(111041/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,2,8),true,(111041/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(13171/125000)⟩,
    ⟨areaIndex (0,2,7),true,(22077/200000)⟩,
    ⟨areaIndex (4,7,8),true,(265833/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(320667/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(279051/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(452867/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(334701/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 32,[237,
    31,
    6,
    280,
    297],⟨areaIndex (1,7,8),true,(13087/100000)⟩⟩,
    .regular ⟨.polynomial 21,[308,
    255,
    29,
    2,
    293],⟨areaIndex (1,3,8),true,(114139/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    269,
    294],⟨areaIndex (2,4,7),true,(26747/250000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    261,
    29,
    35,
    294],⟨areaIndex (2,3,4),true,(186501/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    262,
    239,
    36,
    295],⟨areaIndex (2,4,8),true,(205477/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    259,
    33,
    272,
    297],⟨areaIndex (2,3,8),true,(6021/50000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    260,
    12,
    273,
    298],⟨areaIndex (2,7,8),true,(54693/500000)⟩⟩,
    .regular ⟨.polynomial 33,[301,
    22,
    293,
    21,
    254],⟨areaIndex (3,5,6),true,(93233/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,6),true,(93233/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(54693/500000)⟩,
    ⟨areaIndex (2,3,8),true,(6021/50000)⟩,
    ⟨areaIndex (2,4,8),true,(205477/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(186501/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(26747/250000)⟩,
    ⟨areaIndex (1,3,8),true,(114139/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(13087/100000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 30,[34,
    292,
    302,
    15,
    300],⟨areaIndex (0,4,6),true,(49943/500000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    263,
    17,
    267,
    268],⟨areaIndex (0,3,8),true,(136467/500000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    264,
    18,
    268,
    301],⟨areaIndex (3,4,7),true,(182453/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    269,
    246,
    0,
    261],⟨areaIndex (0,3,4),true,(180451/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[306,
    18,
    2,
    296,
    304],⟨areaIndex (0,6,8),true,(70477/500000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    271,
    11,
    35,
    268],⟨areaIndex (1,3,4),true,(161303/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    265,
    18,
    272,
    274],⟨areaIndex (1,4,8),true,(227499/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    266,
    19,
    273,
    285],⟨areaIndex (3,4,5),true,(138667/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,5),true,(138667/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(227499/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(161303/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(70477/500000)⟩,
    ⟨areaIndex (0,3,4),true,(180451/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(182453/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(136467/500000)⟩,
    ⟨areaIndex (0,4,6),true,(49943/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 24,[20,
    19,
    250,
    267,
    286],⟨areaIndex (4,5,7),true,(16259/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[322,
    288,
    8,
    321,
    28,
    2],⟨areaIndex (1,6,8),true,(113211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[323,
    289,
    9,
    322,
    28,
    300,
    14],⟨areaIndex (2,3,6),true,(161707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[324,
    290,
    10,
    323,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(47801/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[325,
    291,
    11,
    324,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(170033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[326,
    292,
    12,
    325,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(55267/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[324,
    4,
    9,
    326,
    312,
    26,
    273],⟨areaIndex (4,5,6),true,(67469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[322,
    286,
    309,
    321,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(75727/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,6),true,(75727/500000)⟩,
    ⟨areaIndex (4,5,6),true,(67469/500000)⟩,
    ⟨areaIndex (6,7,8),true,(55267/250000)⟩,
    ⟨areaIndex (3,6,7),true,(170033/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(47801/250000)⟩,
    ⟨areaIndex (2,3,6),true,(161707/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(113211/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(16259/125000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[323,
    287,
    310,
    322,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(71387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[317,
    4,
    309,
    319,
    13,
    32],⟨areaIndex (0,4,6),true,(20009/200000)⟩⟩,
    .regular ⟨.polynomial 12,[330,
    13,
    8],⟨areaIndex (0,1,8),true,(69433/200000)⟩⟩,
    .regular ⟨.polynomial 13,[321,
    325,
    8],⟨areaIndex (0,2,3),true,(347707/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[326,
    15,
    8],⟨areaIndex (0,2,8),true,(212579/500000)⟩⟩,
    .regular ⟨.polynomial 15,[323,
    313,
    8],⟨areaIndex (0,3,7),true,(356033/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    314,
    5],⟨areaIndex (0,4,7),true,(335819/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[315,
    18,
    9],⟨areaIndex (0,7,8),true,(227511/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,7,8),true,(227511/500000)⟩,
    ⟨areaIndex (0,4,7),true,(335819/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(356033/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(212579/500000)⟩,
    ⟨areaIndex (0,2,3),true,(347707/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(69433/200000)⟩,
    ⟨areaIndex (0,4,6),true,(20009/200000)⟩,
    ⟨areaIndex (4,6,7),true,(71387/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 34,[301,
    309,
    24],⟨areaIndex (1,3,5),true,(279233/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[302,
    304,
    10],⟨areaIndex (1,4,5),true,(160469/500000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    287,
    292],⟨areaIndex (4,7,8),true,(66533/250000)⟩⟩,
    .regular ⟨.polynomial 20,[272,
    302,
    5,
    315,
    310],⟨areaIndex (0,2,7),true,(6901/62500)⟩⟩,
    .regular ⟨.polynomial 20,[273,
    303,
    6,
    316,
    333],⟨areaIndex (1,3,7),true,(52699/500000)⟩⟩,
    .regular ⟨.polynomial 26,[345,
    30,
    8,
    317,
    334],⟨areaIndex (1,2,8),true,(11169/100000)⟩⟩,
    .regular ⟨.polynomial 32,[275,
    31,
    6,
    318,
    335],⟨areaIndex (1,7,8),true,(16443/125000)⟩⟩,
    .regular ⟨.polynomial 21,[346,
    293,
    29,
    2,
    331],⟨areaIndex (1,3,8),true,(57127/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,3,8),true,(57127/500000)⟩,
    ⟨areaIndex (1,7,8),true,(16443/125000)⟩,
    ⟨areaIndex (1,2,8),true,(11169/100000)⟩,
    ⟨areaIndex (1,3,7),true,(52699/500000)⟩,
    ⟨areaIndex (0,2,7),true,(6901/62500)⟩,
    ⟨areaIndex (4,7,8),true,(66533/250000)⟩,
    ⟨areaIndex (1,4,5),true,(160469/500000)⟩,
    ⟨areaIndex (1,3,5),true,(279233/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 22,[4,
    29,
    9,
    307,
    332],⟨areaIndex (2,4,7),true,(53643/500000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    299,
    29,
    35,
    332],⟨areaIndex (2,3,4),true,(46691/250000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    300,
    277,
    36,
    333],⟨areaIndex (2,4,8),true,(12911/62500)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    297,
    33,
    310,
    335],⟨areaIndex (2,3,8),true,(120531/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    298,
    12,
    311,
    336],⟨areaIndex (2,7,8),true,(10981/100000)⟩⟩,
    .regular ⟨.polynomial 33,[339,
    22,
    331,
    21,
    292],⟨areaIndex (3,5,6),true,(23351/250000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    330,
    340,
    15,
    338],⟨areaIndex (0,4,6),true,(50131/500000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    301,
    17,
    305,
    306],⟨areaIndex (0,3,8),true,(273207/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,8),true,(273207/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(50131/500000)⟩,
    ⟨areaIndex (3,5,6),true,(23351/250000)⟩,
    ⟨areaIndex (2,7,8),true,(10981/100000)⟩,
    ⟨areaIndex (2,3,8),true,(120531/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(12911/62500)⟩,
    ⟨areaIndex (2,3,4),true,(46691/250000)⟩,
    ⟨areaIndex (2,4,7),true,(53643/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 2,[36,
    302,
    18,
    306,
    339],⟨areaIndex (3,4,7),true,(36527/200000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    307,
    284,
    0,
    299],⟨areaIndex (0,3,4),true,(180981/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[344,
    18,
    2,
    334,
    342],⟨areaIndex (0,6,8),true,(5657/40000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    309,
    11,
    35,
    306],⟨areaIndex (1,3,4),true,(161439/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    303,
    18,
    310,
    312],⟨areaIndex (1,4,8),true,(227691/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    304,
    19,
    311,
    323],⟨areaIndex (3,4,5),true,(4337/31250)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    288,
    305,
    324],⟨areaIndex (4,5,7),true,(26059/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[360,
    326,
    8,
    359,
    28,
    2],⟨areaIndex (1,6,8),true,(11347/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,6,8),true,(11347/100000)⟩,
    ⟨areaIndex (4,5,7),true,(26059/200000)⟩,
    ⟨areaIndex (3,4,5),true,(4337/31250)⟩,
    ⟨areaIndex (1,4,8),true,(227691/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(161439/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(5657/40000)⟩,
    ⟨areaIndex (0,3,4),true,(180981/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(36527/200000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[361,
    327,
    9,
    360,
    28,
    338,
    14],⟨areaIndex (2,3,6),true,(20223/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[362,
    328,
    10,
    361,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(96147/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[363,
    329,
    11,
    362,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(42529/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[364,
    330,
    12,
    363,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(221961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[362,
    4,
    9,
    364,
    350,
    26,
    311],⟨areaIndex (4,5,6),true,(16891/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[360,
    324,
    347,
    359,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(151651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[361,
    325,
    348,
    360,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(71589/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[355,
    4,
    347,
    357,
    13,
    32],⟨areaIndex (0,4,6),true,(20073/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,4,6),true,(20073/200000)⟩,
    ⟨areaIndex (4,6,7),true,(71589/500000)⟩,
    ⟨areaIndex (3,4,6),true,(151651/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(16891/125000)⟩,
    ⟨areaIndex (6,7,8),true,(221961/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(42529/250000)⟩,
    ⟨areaIndex (2,6,8),true,(96147/500000)⟩,
    ⟨areaIndex (2,3,6),true,(20223/125000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 12,[368,
    13,
    8],⟨areaIndex (0,1,8),true,(69579/200000)⟩⟩,
    .regular ⟨.polynomial 13,[359,
    363,
    8],⟨areaIndex (0,2,3),true,(43473/125000)⟩⟩,
    .regular ⟨.polynomial 14,[364,
    15,
    8],⟨areaIndex (0,2,8),true,(426719/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[361,
    351,
    8],⟨areaIndex (0,3,7),true,(89029/250000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    352,
    5],⟨areaIndex (0,4,7),true,(336543/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[353,
    18,
    9],⟨areaIndex (0,7,8),true,(228193/500000)⟩⟩,
    .regular ⟨.polynomial 34,[339,
    347,
    24],⟨areaIndex (1,3,5),true,(69851/250000)⟩⟩,
    .regular ⟨.polynomial 19,[340,
    342,
    10],⟨areaIndex (1,4,5),true,(40141/125000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,4,5),true,(40141/125000)⟩,
    ⟨areaIndex (1,3,5),true,(69851/250000)⟩,
    ⟨areaIndex (0,7,8),true,(228193/500000)⟩,
    ⟨areaIndex (0,4,7),true,(336543/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(89029/250000)⟩,
    ⟨areaIndex (0,2,8),true,(426719/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(43473/125000)⟩,
    ⟨areaIndex (0,1,8),true,(69579/200000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 25,[23,
    325,
    330],⟨areaIndex (4,7,8),true,(133157/500000)⟩⟩,
    .regular ⟨.polynomial 20,[310,
    340,
    5,
    353,
    348],⟨areaIndex (0,2,7),true,(55217/500000)⟩⟩,
    .regular ⟨.polynomial 20,[311,
    341,
    6,
    354,
    371],⟨areaIndex (1,3,7),true,(21083/200000)⟩⟩,
    .regular ⟨.polynomial 26,[383,
    30,
    8,
    355,
    372],⟨areaIndex (1,2,8),true,(22421/200000)⟩⟩,
    .regular ⟨.polynomial 32,[313,
    31,
    6,
    356,
    373],⟨areaIndex (1,7,8),true,(13197/100000)⟩⟩,
    .regular ⟨.polynomial 21,[384,
    331,
    29,
    2,
    369],⟨areaIndex (1,3,8),true,(28581/250000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    345,
    370],⟨areaIndex (2,4,7),true,(26869/250000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    337,
    29,
    35,
    370],⟨areaIndex (2,3,4),true,(18693/100000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,4),true,(18693/100000)⟩,
    ⟨areaIndex (2,4,7),true,(26869/250000)⟩,
    ⟨areaIndex (1,3,8),true,(28581/250000)⟩,
    ⟨areaIndex (1,7,8),true,(13197/100000)⟩,
    ⟨areaIndex (1,2,8),true,(22421/200000)⟩,
    ⟨areaIndex (1,3,7),true,(21083/200000)⟩,
    ⟨areaIndex (0,2,7),true,(55217/500000)⟩,
    ⟨areaIndex (4,7,8),true,(133157/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 28,[13,
    338,
    315,
    36,
    371],⟨areaIndex (2,4,8),true,(2591/12500)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    335,
    33,
    348,
    373],⟨areaIndex (2,3,8),true,(120599/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    336,
    12,
    349,
    374],⟨areaIndex (2,7,8),true,(110079/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[377,
    22,
    369,
    21,
    330],⟨areaIndex (3,5,6),true,(9353/100000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    368,
    378,
    15,
    376],⟨areaIndex (0,4,6),true,(20101/200000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    339,
    17,
    343,
    344],⟨areaIndex (0,3,8),true,(136689/500000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    340,
    18,
    344,
    377],⟨areaIndex (3,4,7),true,(182749/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    345,
    322,
    0,
    337],⟨areaIndex (0,3,4),true,(45331/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,4),true,(45331/250000)⟩,
    ⟨areaIndex (3,4,7),true,(182749/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(136689/500000)⟩,
    ⟨areaIndex (0,4,6),true,(20101/200000)⟩,
    ⟨areaIndex (3,5,6),true,(9353/100000)⟩,
    ⟨areaIndex (2,7,8),true,(110079/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(120599/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(2591/12500)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 4,[382,
    18,
    2,
    372,
    380],⟨areaIndex (0,6,8),true,(141723/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    347,
    11,
    35,
    344],⟨areaIndex (1,3,4),true,(4039/25000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    341,
    18,
    348,
    350],⟨areaIndex (1,4,8),true,(227831/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    342,
    19,
    349,
    361],⟨areaIndex (3,4,5),true,(138869/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    326,
    343,
    362],⟨areaIndex (4,5,7),true,(3261/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[398,
    364,
    8,
    397,
    28,
    2],⟨areaIndex (1,6,8),true,(113641/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[399,
    365,
    9,
    398,
    28,
    376,
    14],⟨areaIndex (2,3,6),true,(20229/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[400,
    366,
    10,
    399,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(6031/31250)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,6,8),true,(6031/31250)⟩,
    ⟨areaIndex (2,3,6),true,(20229/125000)⟩,
    ⟨areaIndex (1,6,8),true,(113641/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(3261/25000)⟩,
    ⟨areaIndex (3,4,5),true,(138869/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(227831/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(4039/25000)⟩,
    ⟨areaIndex (0,6,8),true,(141723/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[401,
    367,
    11,
    400,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(34033/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[402,
    368,
    12,
    401,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(55631/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[400,
    4,
    9,
    402,
    388,
    26,
    349],⟨areaIndex (4,5,6),true,(33813/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[398,
    362,
    385,
    397,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(18973/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[399,
    363,
    386,
    398,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(71719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[393,
    4,
    385,
    395,
    13,
    32],⟨areaIndex (0,4,6),true,(25143/250000)⟩⟩,
    .regular ⟨.polynomial 12,[406,
    13,
    8],⟨areaIndex (0,1,8),true,(87091/250000)⟩⟩,
    .regular ⟨.polynomial 13,[397,
    401,
    8],⟨areaIndex (0,2,3),true,(43479/125000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,3),true,(43479/125000)⟩,
    ⟨areaIndex (0,1,8),true,(87091/250000)⟩,
    ⟨areaIndex (0,4,6),true,(25143/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71719/500000)⟩,
    ⟨areaIndex (3,4,6),true,(18973/125000)⟩,
    ⟨areaIndex (4,5,6),true,(33813/250000)⟩,
    ⟨areaIndex (6,7,8),true,(55631/250000)⟩,
    ⟨areaIndex (3,6,7),true,(34033/200000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 14,[402,
    15,
    8],⟨areaIndex (0,2,8),true,(85543/200000)⟩⟩,
    .regular ⟨.polynomial 15,[399,
    389,
    8],⟨areaIndex (0,3,7),true,(71233/200000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    390,
    5],⟨areaIndex (0,4,7),true,(33701/100000)⟩⟩,
    .regular ⟨.polynomial 31,[391,
    18,
    9],⟨areaIndex (0,7,8),true,(457247/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[377,
    385,
    24],⟨areaIndex (1,3,5),true,(27953/100000)⟩⟩,
    .regular ⟨.polynomial 19,[378,
    380,
    10],⟨areaIndex (1,4,5),true,(80313/250000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    363,
    368],⟨areaIndex (4,7,8),true,(66607/250000)⟩⟩,
    .regular ⟨.polynomial 20,[348,
    378,
    5,
    391,
    386],⟨areaIndex (0,2,7),true,(22089/200000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,2,7),true,(22089/200000)⟩,
    ⟨areaIndex (4,7,8),true,(66607/250000)⟩,
    ⟨areaIndex (1,4,5),true,(80313/250000)⟩,
    ⟨areaIndex (1,3,5),true,(27953/100000)⟩,
    ⟨areaIndex (0,7,8),true,(457247/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(33701/100000)⟩,
    ⟨areaIndex (0,3,7),true,(71233/200000)⟩,
    ⟨areaIndex (0,2,8),true,(85543/200000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 20,[349,
    379,
    6,
    392,
    409],⟨areaIndex (1,3,7),true,(4217/40000)⟩⟩,
    .regular ⟨.polynomial 26,[421,
    30,
    8,
    393,
    410],⟨areaIndex (1,2,8),true,(112369/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[351,
    31,
    6,
    394,
    411],⟨areaIndex (1,7,8),true,(1653/12500)⟩⟩,
    .regular ⟨.polynomial 21,[422,
    369,
    29,
    2,
    407],⟨areaIndex (1,3,8),true,(114367/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    383,
    408],⟨areaIndex (2,4,7),true,(107597/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    375,
    29,
    35,
    408],⟨areaIndex (2,3,4),true,(37407/200000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    376,
    353,
    36,
    409],⟨areaIndex (2,4,8),true,(12983/62500)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    373,
    33,
    386,
    411],⟨areaIndex (2,3,8),true,(60321/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,8),true,(60321/500000)⟩,
    ⟨areaIndex (2,4,8),true,(12983/62500)⟩,
    ⟨areaIndex (2,3,4),true,(37407/200000)⟩,
    ⟨areaIndex (2,4,7),true,(107597/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(114367/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(1653/12500)⟩,
    ⟨areaIndex (1,2,8),true,(112369/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(4217/40000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 29,[8,
    374,
    12,
    387,
    412],⟨areaIndex (2,7,8),true,(13781/125000)⟩⟩,
    .regular ⟨.polynomial 33,[415,
    22,
    407,
    21,
    368],⟨areaIndex (3,5,6),true,(46807/500000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    406,
    416,
    15,
    414],⟨areaIndex (0,4,6),true,(100663/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    377,
    17,
    381,
    382],⟨areaIndex (0,3,8),true,(54697/200000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    378,
    18,
    382,
    415],⟨areaIndex (3,4,7),true,(182821/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    383,
    360,
    0,
    375],⟨areaIndex (0,3,4),true,(36309/200000)⟩⟩,
    .regular ⟨.polynomial 4,[420,
    18,
    2,
    410,
    418],⟨areaIndex (0,6,8),true,(141911/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    385,
    11,
    35,
    382],⟨areaIndex (1,3,4),true,(10103/62500)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,3,4),true,(10103/62500)⟩,
    ⟨areaIndex (0,6,8),true,(141911/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(36309/200000)⟩,
    ⟨areaIndex (3,4,7),true,(182821/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(54697/200000)⟩,
    ⟨areaIndex (0,4,6),true,(100663/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(46807/500000)⟩,
    ⟨areaIndex (2,7,8),true,(13781/125000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 6,[0,
    379,
    18,
    386,
    388],⟨areaIndex (1,4,8),true,(56981/250000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    380,
    19,
    387,
    399],⟨areaIndex (3,4,5),true,(69463/500000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    364,
    381,
    400],⟨areaIndex (4,5,7),true,(32633/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[436,
    402,
    8,
    435,
    28,
    2],⟨areaIndex (1,6,8),true,(14219/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[437,
    403,
    9,
    436,
    28,
    414,
    14],⟨areaIndex (2,3,6),true,(80931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[438,
    404,
    10,
    437,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(193437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[439,
    405,
    11,
    438,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(34039/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[440,
    406,
    12,
    439,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(222879/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (6,7,8),true,(222879/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(34039/200000)⟩,
    ⟨areaIndex (2,6,8),true,(193437/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(80931/500000)⟩,
    ⟨areaIndex (1,6,8),true,(14219/125000)⟩,
    ⟨areaIndex (4,5,7),true,(32633/250000)⟩,
    ⟨areaIndex (3,4,5),true,(69463/500000)⟩,
    ⟨areaIndex (1,4,8),true,(56981/250000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[438,
    4,
    9,
    440,
    426,
    26,
    387],⟨areaIndex (4,5,6),true,(135331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[436,
    400,
    423,
    435,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(151871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[437,
    401,
    424,
    436,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(35901/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[431,
    4,
    423,
    433,
    13,
    32],⟨areaIndex (0,4,6),true,(50353/500000)⟩⟩,
    .regular ⟨.polynomial 12,[444,
    13,
    8],⟨areaIndex (0,1,8),true,(348663/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[435,
    439,
    8],⟨areaIndex (0,2,3),true,(173931/500000)⟩⟩,
    .regular ⟨.polynomial 14,[440,
    15,
    8],⟨areaIndex (0,2,8),true,(107087/250000)⟩⟩,
    .regular ⟨.polynomial 15,[437,
    427,
    8],⟨areaIndex (0,3,7),true,(71239/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,7),true,(71239/200000)⟩,
    ⟨areaIndex (0,2,8),true,(107087/250000)⟩,
    ⟨areaIndex (0,2,3),true,(173931/500000)⟩,
    ⟨areaIndex (0,1,8),true,(348663/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(50353/500000)⟩,
    ⟨areaIndex (4,6,7),true,(35901/250000)⟩,
    ⟨areaIndex (3,4,6),true,(151871/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(135331/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 17,[4,
    428,
    5],⟨areaIndex (0,4,7),true,(33731/100000)⟩⟩,
    .regular ⟨.polynomial 31,[429,
    18,
    9],⟨areaIndex (0,7,8),true,(45779/100000)⟩⟩,
    .regular ⟨.polynomial 34,[415,
    423,
    24],⟨areaIndex (1,3,5),true,(139807/500000)⟩⟩,
    .regular ⟨.polynomial 19,[416,
    418,
    10],⟨areaIndex (1,4,5),true,(321331/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    401,
    406],⟨areaIndex (4,7,8),true,(533/2000)⟩⟩,
    .regular ⟨.polynomial 20,[386,
    416,
    5,
    429,
    424],⟨areaIndex (0,2,7),true,(27613/250000)⟩⟩,
    .regular ⟨.polynomial 20,[387,
    417,
    6,
    430,
    447],⟨areaIndex (1,3,7),true,(105431/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[459,
    30,
    8,
    431,
    448],⟨areaIndex (1,2,8),true,(14067/125000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,2,8),true,(14067/125000)⟩,
    ⟨areaIndex (1,3,7),true,(105431/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(27613/250000)⟩,
    ⟨areaIndex (4,7,8),true,(533/2000)⟩,
    ⟨areaIndex (1,4,5),true,(321331/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(139807/500000)⟩,
    ⟨areaIndex (0,7,8),true,(45779/100000)⟩,
    ⟨areaIndex (0,4,7),true,(33731/100000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 32,[389,
    31,
    6,
    432,
    449],⟨areaIndex (1,7,8),true,(13241/100000)⟩⟩,
    .regular ⟨.polynomial 21,[460,
    407,
    29,
    2,
    445],⟨areaIndex (1,3,8),true,(57197/500000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    421,
    446],⟨areaIndex (2,4,7),true,(53837/500000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    413,
    29,
    35,
    446],⟨areaIndex (2,3,4),true,(187103/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    414,
    391,
    36,
    447],⟨areaIndex (2,4,8),true,(208013/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    411,
    33,
    424,
    449],⟨areaIndex (2,3,8),true,(30167/250000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    412,
    12,
    425,
    450],⟨areaIndex (2,7,8),true,(22071/200000)⟩⟩,
    .regular ⟨.polynomial 33,[453,
    22,
    445,
    21,
    406],⟨areaIndex (3,5,6),true,(23417/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,5,6),true,(23417/250000)⟩,
    ⟨areaIndex (2,7,8),true,(22071/200000)⟩,
    ⟨areaIndex (2,3,8),true,(30167/250000)⟩,
    ⟨areaIndex (2,4,8),true,(208013/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(187103/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(53837/500000)⟩,
    ⟨areaIndex (1,3,8),true,(57197/500000)⟩,
    ⟨areaIndex (1,7,8),true,(13241/100000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 30,[34,
    444,
    454,
    15,
    452],⟨areaIndex (0,4,6),true,(25191/250000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    415,
    17,
    419,
    420],⟨areaIndex (0,3,8),true,(273553/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    416,
    18,
    420,
    453],⟨areaIndex (3,4,7),true,(91433/500000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    421,
    398,
    0,
    413],⟨areaIndex (0,3,4),true,(90843/500000)⟩⟩,
    .regular ⟨.polynomial 4,[458,
    18,
    2,
    448,
    456],⟨areaIndex (0,6,8),true,(14203/100000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    423,
    11,
    35,
    420],⟨areaIndex (1,3,4),true,(80853/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    417,
    18,
    424,
    426],⟨areaIndex (1,4,8),true,(14249/62500)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    418,
    19,
    425,
    437],⟨areaIndex (3,4,5),true,(69481/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,4,5),true,(69481/500000)⟩,
    ⟨areaIndex (1,4,8),true,(14249/62500)⟩,
    ⟨areaIndex (1,3,4),true,(80853/500000)⟩,
    ⟨areaIndex (0,6,8),true,(14203/100000)⟩,
    ⟨areaIndex (0,3,4),true,(90843/500000)⟩,
    ⟨areaIndex (3,4,7),true,(91433/500000)⟩,
    ⟨areaIndex (0,3,8),true,(273553/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(25191/250000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 24,[20,
    19,
    402,
    419,
    438],⟨areaIndex (4,5,7),true,(130591/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[474,
    440,
    8,
    473,
    28,
    2],⟨areaIndex (1,6,8),true,(113823/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[475,
    441,
    9,
    474,
    28,
    452,
    14],⟨areaIndex (2,3,6),true,(161881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[476,
    442,
    10,
    475,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(193719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[477,
    443,
    11,
    476,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(170213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[478,
    444,
    12,
    477,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(3486/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[476,
    4,
    9,
    478,
    464,
    26,
    425],⟨areaIndex (4,5,6),true,(135381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[474,
    438,
    461,
    473,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(151927/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,6),true,(151927/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(135381/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(3486/15625)⟩,
    ⟨areaIndex (3,6,7),true,(170213/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(193719/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(161881/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(113823/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(130591/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[475,
    439,
    462,
    474,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(14371/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[469,
    4,
    461,
    471,
    13,
    32],⟨areaIndex (0,4,6),true,(100791/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[482,
    13,
    8],⟨areaIndex (0,1,8),true,(348853/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[473,
    477,
    8],⟨areaIndex (0,2,3),true,(347881/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[478,
    15,
    8],⟨areaIndex (0,2,8),true,(428749/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[475,
    465,
    8],⟨areaIndex (0,3,7),true,(356213/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    466,
    5],⟨areaIndex (0,4,7),true,(337501/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[467,
    18,
    9],⟨areaIndex (0,7,8),true,(229067/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,7,8),true,(229067/500000)⟩,
    ⟨areaIndex (0,4,7),true,(337501/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(356213/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(428749/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(347881/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(348853/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(100791/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(14371/100000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 34,[453,
    461,
    24],⟨areaIndex (1,3,5),true,(69917/250000)⟩⟩,
    .regular ⟨.polynomial 19,[454,
    456,
    10],⟨areaIndex (1,4,5),true,(321381/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    439,
    444],⟨areaIndex (4,7,8),true,(53309/200000)⟩⟩,
    .regular ⟨.polynomial 20,[424,
    454,
    5,
    467,
    462],⟨areaIndex (0,2,7),true,(22091/200000)⟩⟩,
    .regular ⟨.polynomial 20,[425,
    455,
    6,
    468,
    485],⟨areaIndex (1,3,7),true,(21087/200000)⟩⟩,
    .regular ⟨.polynomial 26,[497,
    30,
    8,
    469,
    486],⟨areaIndex (1,2,8),true,(112643/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[427,
    31,
    6,
    470,
    487],⟨areaIndex (1,7,8),true,(132517/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[498,
    445,
    29,
    2,
    483],⟨areaIndex (1,3,8),true,(28603/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,3,8),true,(28603/250000)⟩,
    ⟨areaIndex (1,7,8),true,(132517/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(112643/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(21087/200000)⟩,
    ⟨areaIndex (0,2,7),true,(22091/200000)⟩,
    ⟨areaIndex (4,7,8),true,(53309/200000)⟩,
    ⟨areaIndex (1,4,5),true,(321381/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(69917/250000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 22,[4,
    29,
    9,
    459,
    484],⟨areaIndex (2,4,7),true,(107723/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    451,
    29,
    35,
    484],⟨areaIndex (2,3,4),true,(37429/200000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    452,
    429,
    36,
    485],⟨areaIndex (2,4,8),true,(104097/500000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    449,
    33,
    462,
    487],⟨areaIndex (2,3,8),true,(24137/200000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    450,
    12,
    463,
    488],⟨areaIndex (2,7,8),true,(55211/500000)⟩⟩,
    .regular ⟨.polynomial 33,[491,
    22,
    483,
    21,
    444],⟨areaIndex (3,5,6),true,(93703/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    482,
    492,
    15,
    490],⟨areaIndex (0,4,6),true,(25207/250000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    453,
    17,
    457,
    458],⟨areaIndex (0,3,8),true,(68399/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,8),true,(68399/250000)⟩,
    ⟨areaIndex (0,4,6),true,(25207/250000)⟩,
    ⟨areaIndex (3,5,6),true,(93703/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(55211/500000)⟩,
    ⟨areaIndex (2,3,8),true,(24137/200000)⟩,
    ⟨areaIndex (2,4,8),true,(104097/500000)⟩,
    ⟨areaIndex (2,3,4),true,(37429/200000)⟩,
    ⟨areaIndex (2,4,7),true,(107723/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 2,[36,
    454,
    18,
    458,
    491],⟨areaIndex (3,4,7),true,(36579/200000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    459,
    436,
    0,
    451],⟨areaIndex (0,3,4),true,(181777/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[496,
    18,
    2,
    486,
    494],⟨areaIndex (0,6,8),true,(28421/200000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    461,
    11,
    35,
    458],⟨areaIndex (1,3,4),true,(161743/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    455,
    18,
    462,
    464],⟨areaIndex (1,4,8),true,(114011/500000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    456,
    19,
    463,
    475],⟨areaIndex (3,4,5),true,(69493/500000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    440,
    457,
    476],⟨areaIndex (4,5,7),true,(32657/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[512,
    478,
    8,
    511,
    28,
    2],⟨areaIndex (1,6,8),true,(28467/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,6,8),true,(28467/250000)⟩,
    ⟨areaIndex (4,5,7),true,(32657/250000)⟩,
    ⟨areaIndex (3,4,5),true,(69493/500000)⟩,
    ⟨areaIndex (1,4,8),true,(114011/500000)⟩,
    ⟨areaIndex (1,3,4),true,(161743/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(28421/200000)⟩,
    ⟨areaIndex (0,3,4),true,(181777/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(36579/200000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[513,
    479,
    9,
    512,
    28,
    490,
    14],⟨areaIndex (2,3,6),true,(161893/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[514,
    480,
    10,
    513,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(193899/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[515,
    481,
    11,
    514,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(6809/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[516,
    482,
    12,
    515,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(44649/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[514,
    4,
    9,
    516,
    502,
    26,
    463],⟨areaIndex (4,5,6),true,(135413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[512,
    476,
    499,
    511,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(151963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[513,
    477,
    500,
    512,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(71889/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[507,
    4,
    499,
    509,
    13,
    32],⟨areaIndex (0,4,6),true,(50423/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,6),true,(50423/500000)⟩,
    ⟨areaIndex (4,6,7),true,(71889/500000)⟩,
    ⟨areaIndex (3,4,6),true,(151963/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(135413/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(44649/200000)⟩,
    ⟨areaIndex (3,6,7),true,(6809/40000)⟩,
    ⟨areaIndex (2,6,8),true,(193899/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(161893/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 12,[520,
    13,
    8],⟨areaIndex (0,1,8),true,(348973/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[511,
    515,
    8],⟨areaIndex (0,2,3),true,(347893/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[516,
    15,
    8],⟨areaIndex (0,2,8),true,(107251/250000)⟩⟩,
    .regular ⟨.polynomial 15,[513,
    503,
    8],⟨areaIndex (0,3,7),true,(14249/40000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    504,
    5],⟨areaIndex (0,4,7),true,(42203/125000)⟩⟩,
    .regular ⟨.polynomial 31,[505,
    18,
    9],⟨areaIndex (0,7,8),true,(9167/20000)⟩⟩,
    .regular ⟨.polynomial 34,[491,
    499,
    24],⟨areaIndex (1,3,5),true,(279703/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[492,
    494,
    10],⟨areaIndex (1,4,5),true,(321413/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,4,5),true,(321413/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(279703/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(9167/20000)⟩,
    ⟨areaIndex (0,4,7),true,(42203/125000)⟩,
    ⟨areaIndex (0,3,7),true,(14249/40000)⟩,
    ⟨areaIndex (0,2,8),true,(107251/250000)⟩,
    ⟨areaIndex (0,2,3),true,(347893/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(348973/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 25,[23,
    477,
    482],⟨areaIndex (4,7,8),true,(133287/500000)⟩⟩,
    .regular ⟨.polynomial 20,[462,
    492,
    5,
    505,
    500],⟨areaIndex (0,2,7),true,(55229/500000)⟩⟩,
    .regular ⟨.polynomial 20,[463,
    493,
    6,
    506,
    523],⟨areaIndex (1,3,7),true,(52719/500000)⟩⟩,
    .regular ⟨.polynomial 26,[535,
    30,
    8,
    507,
    524],⟨areaIndex (1,2,8),true,(11271/100000)⟩⟩,
    .regular ⟨.polynomial 32,[465,
    31,
    6,
    508,
    525],⟨areaIndex (1,7,8),true,(26517/200000)⟩⟩,
    .regular ⟨.polynomial 21,[536,
    483,
    29,
    2,
    521],⟨areaIndex (1,3,8),true,(114423/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    497,
    522],⟨areaIndex (2,4,7),true,(21551/200000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    489,
    29,
    35,
    522],⟨areaIndex (2,3,4),true,(187173/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,3,4),true,(187173/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(21551/200000)⟩,
    ⟨areaIndex (1,3,8),true,(114423/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(26517/200000)⟩,
    ⟨areaIndex (1,2,8),true,(11271/100000)⟩,
    ⟨areaIndex (1,3,7),true,(52719/500000)⟩,
    ⟨areaIndex (0,2,7),true,(55229/500000)⟩,
    ⟨areaIndex (4,7,8),true,(133287/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 28,[13,
    490,
    467,
    36,
    523],⟨areaIndex (2,4,8),true,(52077/250000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    487,
    33,
    500,
    525],⟨areaIndex (2,3,8),true,(15087/125000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    488,
    12,
    501,
    526],⟨areaIndex (2,7,8),true,(22093/200000)⟩⟩,
    .regular ⟨.polynomial 33,[529,
    22,
    521,
    21,
    482],⟨areaIndex (3,5,6),true,(3749/40000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    520,
    530,
    15,
    528],⟨areaIndex (0,4,6),true,(10087/100000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    491,
    17,
    495,
    496],⟨areaIndex (0,3,8),true,(34203/125000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    492,
    18,
    496,
    529],⟨areaIndex (3,4,7),true,(91457/500000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    497,
    474,
    0,
    489],⟨areaIndex (0,3,4),true,(36367/200000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,4),true,(36367/200000)⟩,
    ⟨areaIndex (3,4,7),true,(91457/500000)⟩,
    ⟨areaIndex (0,3,8),true,(34203/125000)⟩,
    ⟨areaIndex (0,4,6),true,(10087/100000)⟩,
    ⟨areaIndex (3,5,6),true,(3749/40000)⟩,
    ⟨areaIndex (2,7,8),true,(22093/200000)⟩,
    ⟨areaIndex (2,3,8),true,(15087/125000)⟩,
    ⟨areaIndex (2,4,8),true,(52077/250000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 4,[534,
    18,
    2,
    524,
    532],⟨areaIndex (0,6,8),true,(142153/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    499,
    11,
    35,
    496],⟨areaIndex (1,3,4),true,(20221/125000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    493,
    18,
    500,
    502],⟨areaIndex (1,4,8),true,(114023/500000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    494,
    19,
    501,
    513],⟨areaIndex (3,4,5),true,(139/1000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    478,
    495,
    514],⟨areaIndex (4,5,7),true,(32663/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[550,
    516,
    8,
    549,
    28,
    2],⟨areaIndex (1,6,8),true,(113897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[551,
    517,
    9,
    550,
    28,
    528,
    14],⟨areaIndex (2,3,6),true,(161901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[552,
    518,
    10,
    551,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(48503/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,6,8),true,(48503/250000)⟩,
    ⟨areaIndex (2,3,6),true,(161901/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(113897/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(32663/250000)⟩,
    ⟨areaIndex (3,4,5),true,(139/1000)⟩,
    ⟨areaIndex (1,4,8),true,(114023/500000)⟩,
    ⟨areaIndex (1,3,4),true,(20221/125000)⟩,
    ⟨areaIndex (0,6,8),true,(142153/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[553,
    519,
    11,
    552,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(170233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[554,
    520,
    12,
    553,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(44667/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[552,
    4,
    9,
    554,
    540,
    26,
    501],⟨areaIndex (4,5,6),true,(135433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[550,
    514,
    537,
    549,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(30397/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[551,
    515,
    538,
    550,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(71911/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[545,
    4,
    537,
    547,
    13,
    32],⟨areaIndex (0,4,6),true,(100881/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[558,
    13,
    8],⟨areaIndex (0,1,8),true,(6981/20000)⟩⟩,
    .regular ⟨.polynomial 13,[549,
    553,
    8],⟨areaIndex (0,2,3),true,(347901/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,2,3),true,(347901/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(6981/20000)⟩,
    ⟨areaIndex (0,4,6),true,(100881/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71911/500000)⟩,
    ⟨areaIndex (3,4,6),true,(30397/200000)⟩,
    ⟨areaIndex (4,5,6),true,(135433/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(44667/200000)⟩,
    ⟨areaIndex (3,6,7),true,(170233/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 14,[554,
    15,
    8],⟨areaIndex (0,2,8),true,(85833/200000)⟩⟩,
    .regular ⟨.polynomial 15,[551,
    541,
    8],⟨areaIndex (0,3,7),true,(356233/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    542,
    5],⟨areaIndex (0,4,7),true,(337703/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[543,
    18,
    9],⟨areaIndex (0,7,8),true,(57311/125000)⟩⟩,
    .regular ⟨.polynomial 34,[529,
    537,
    24],⟨areaIndex (1,3,5),true,(11189/40000)⟩⟩,
    .regular ⟨.polynomial 19,[530,
    532,
    10],⟨areaIndex (1,4,5),true,(321433/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    515,
    520],⟨areaIndex (4,7,8),true,(266593/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[500,
    530,
    5,
    543,
    538],⟨areaIndex (0,2,7),true,(5523/50000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,2,7),true,(5523/50000)⟩,
    ⟨areaIndex (4,7,8),true,(266593/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(321433/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(11189/40000)⟩,
    ⟨areaIndex (0,7,8),true,(57311/125000)⟩,
    ⟨areaIndex (0,4,7),true,(337703/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(356233/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(85833/200000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 20,[501,
    531,
    6,
    544,
    561],⟨areaIndex (1,3,7),true,(105439/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[573,
    30,
    8,
    545,
    562],⟨areaIndex (1,2,8),true,(7047/62500)⟩⟩,
    .regular ⟨.polynomial 32,[503,
    31,
    6,
    546,
    563],⟨areaIndex (1,7,8),true,(33157/250000)⟩⟩,
    .regular ⟨.polynomial 21,[574,
    521,
    29,
    2,
    559],⟨areaIndex (1,3,8),true,(114429/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    535,
    560],⟨areaIndex (2,4,7),true,(4311/40000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    527,
    29,
    35,
    560],⟨areaIndex (2,3,4),true,(18719/100000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    528,
    505,
    36,
    561],⟨areaIndex (2,4,8),true,(208381/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    525,
    33,
    538,
    563],⟨areaIndex (2,3,8),true,(120703/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,3,8),true,(120703/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(208381/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(18719/100000)⟩,
    ⟨areaIndex (2,4,7),true,(4311/40000)⟩,
    ⟨areaIndex (1,3,8),true,(114429/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(33157/250000)⟩,
    ⟨areaIndex (1,2,8),true,(7047/62500)⟩,
    ⟨areaIndex (1,3,7),true,(105439/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 29,[8,
    526,
    12,
    539,
    564],⟨areaIndex (2,7,8),true,(27623/250000)⟩⟩,
    .regular ⟨.polynomial 33,[567,
    22,
    559,
    21,
    520],⟨areaIndex (3,5,6),true,(93739/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    558,
    568,
    15,
    566],⟨areaIndex (0,4,6),true,(3153/31250)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    529,
    17,
    533,
    534],⟨areaIndex (0,3,8),true,(273641/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    530,
    18,
    534,
    567],⟨areaIndex (3,4,7),true,(91463/500000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    535,
    512,
    0,
    527],⟨areaIndex (0,3,4),true,(11367/62500)⟩⟩,
    .regular ⟨.polynomial 4,[572,
    18,
    2,
    562,
    570],⟨areaIndex (0,6,8),true,(142183/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    537,
    11,
    35,
    534],⟨areaIndex (1,3,4),true,(80891/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (1,3,4),true,(80891/500000)⟩,
    ⟨areaIndex (0,6,8),true,(142183/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(11367/62500)⟩,
    ⟨areaIndex (3,4,7),true,(91463/500000)⟩,
    ⟨areaIndex (0,3,8),true,(273641/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(3153/31250)⟩,
    ⟨areaIndex (3,5,6),true,(93739/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(27623/250000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 6,[0,
    531,
    18,
    538,
    540],⟨areaIndex (1,4,8),true,(228061/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    532,
    19,
    539,
    551],⟨areaIndex (3,4,5),true,(13901/100000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    19,
    516,
    533,
    552],⟨areaIndex (4,5,7),true,(130667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[588,
    554,
    8,
    587,
    28,
    2],⟨areaIndex (1,6,8),true,(22783/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[589,
    555,
    9,
    588,
    28,
    566,
    14],⟨areaIndex (2,3,6),true,(80953/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[590,
    556,
    10,
    589,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(48521/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[591,
    557,
    11,
    590,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(170237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[592,
    558,
    12,
    591,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(6981/31250)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (6,7,8),true,(6981/31250)⟩,
    ⟨areaIndex (3,6,7),true,(170237/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(48521/250000)⟩,
    ⟨areaIndex (2,3,6),true,(80953/500000)⟩,
    ⟨areaIndex (1,6,8),true,(22783/200000)⟩,
    ⟨areaIndex (4,5,7),true,(130667/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(13901/100000)⟩,
    ⟨areaIndex (1,4,8),true,(228061/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[590,
    4,
    9,
    592,
    578,
    26,
    539],⟨areaIndex (4,5,6),true,(67723/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[588,
    552,
    575,
    587,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(19/125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[589,
    553,
    576,
    588,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(143849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[583,
    4,
    575,
    585,
    13,
    32],⟨areaIndex (0,4,6),true,(12613/125000)⟩⟩,
    .regular ⟨.polynomial 12,[596,
    13,
    8],⟨areaIndex (0,1,8),true,(174549/500000)⟩⟩,
    .regular ⟨.polynomial 13,[587,
    591,
    8],⟨areaIndex (0,2,3),true,(173953/500000)⟩⟩,
    .regular ⟨.polynomial 14,[592,
    15,
    8],⟨areaIndex (0,2,8),true,(429267/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[589,
    579,
    8],⟨areaIndex (0,3,7),true,(356237/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,3,7),true,(356237/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(429267/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(173953/500000)⟩,
    ⟨areaIndex (0,1,8),true,(174549/500000)⟩,
    ⟨areaIndex (0,4,6),true,(12613/125000)⟩,
    ⟨areaIndex (4,6,7),true,(143849/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(19/125)⟩,
    ⟨areaIndex (4,5,6),true,(67723/500000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 17,[4,
    580,
    5],⟨areaIndex (0,4,7),true,(337753/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[581,
    18,
    9],⟨areaIndex (0,7,8),true,(18343/40000)⟩⟩,
    .regular ⟨.polynomial 34,[567,
    575,
    24],⟨areaIndex (1,3,5),true,(279739/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[568,
    570,
    10],⟨areaIndex (1,4,5),true,(160723/500000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    553,
    558],⟨areaIndex (4,7,8),true,(53321/200000)⟩⟩,
    .regular ⟨.polynomial 20,[538,
    568,
    5,
    581,
    576],⟨areaIndex (0,2,7),true,(110461/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[539,
    569,
    6,
    582,
    599],⟨areaIndex (1,3,7),true,(659/6250)⟩⟩,
    .regular ⟨.polynomial 26,[611,
    30,
    8,
    583,
    600],⟨areaIndex (1,2,8),true,(112779/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,2,8),true,(112779/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(659/6250)⟩,
    ⟨areaIndex (0,2,7),true,(110461/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(53321/200000)⟩,
    ⟨areaIndex (1,4,5),true,(160723/500000)⟩,
    ⟨areaIndex (1,3,5),true,(279739/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(18343/40000)⟩,
    ⟨areaIndex (0,4,7),true,(337753/1000000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 32,[541,
    31,
    6,
    584,
    601],⟨areaIndex (1,7,8),true,(26531/200000)⟩⟩,
    .regular ⟨.polynomial 21,[612,
    559,
    29,
    2,
    597],⟨areaIndex (1,3,8),true,(57217/500000)⟩⟩,
    .regular ⟨.polynomial 22,[4,
    29,
    9,
    573,
    598],⟨areaIndex (2,4,7),true,(26947/250000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    565,
    29,
    35,
    598],⟨areaIndex (2,3,4),true,(93601/500000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    566,
    543,
    36,
    599],⟨areaIndex (2,4,8),true,(208427/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    563,
    33,
    576,
    601],⟨areaIndex (2,3,8),true,(120707/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    564,
    12,
    577,
    602],⟨areaIndex (2,7,8),true,(110509/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[605,
    22,
    597,
    21,
    558],⟨areaIndex (3,5,6),true,(23437/250000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,5,6),true,(23437/250000)⟩,
    ⟨areaIndex (2,7,8),true,(110509/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(120707/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(208427/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(93601/500000)⟩,
    ⟨areaIndex (2,4,7),true,(26947/250000)⟩,
    ⟨areaIndex (1,3,8),true,(57217/500000)⟩,
    ⟨areaIndex (1,7,8),true,(26531/200000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 30,[34,
    596,
    606,
    15,
    604],⟨areaIndex (0,4,6),true,(100913/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    567,
    17,
    571,
    572],⟨areaIndex (0,3,8),true,(68413/250000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    568,
    18,
    572,
    605],⟨areaIndex (3,4,7),true,(182933/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[18,
    573,
    550,
    0,
    565],⟨areaIndex (0,3,4),true,(22737/125000)⟩⟩,
    .regular ⟨.polynomial 4,[610,
    18,
    2,
    600,
    608],⟨areaIndex (0,6,8),true,(71101/500000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    575,
    11,
    35,
    572],⟨areaIndex (1,3,4),true,(2528/15625)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    569,
    18,
    576,
    578],⟨areaIndex (1,4,8),true,(228071/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    570,
    19,
    577,
    589],⟨areaIndex (3,4,5),true,(17377/125000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,5),true,(17377/125000)⟩,
    ⟨areaIndex (1,4,8),true,(228071/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(2528/15625)⟩,
    ⟨areaIndex (0,6,8),true,(71101/500000)⟩,
    ⟨areaIndex (0,3,4),true,(22737/125000)⟩,
    ⟨areaIndex (3,4,7),true,(182933/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68413/250000)⟩,
    ⟨areaIndex (0,4,6),true,(100913/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 24,[20,
    19,
    554,
    571,
    590],⟨areaIndex (4,5,7),true,(130677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[626,
    592,
    8,
    625,
    28,
    2],⟨areaIndex (1,6,8),true,(56963/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[627,
    593,
    9,
    626,
    28,
    604,
    14],⟨areaIndex (2,3,6),true,(16191/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[628,
    594,
    10,
    627,
    28,
    19,
    14],⟨areaIndex (2,6,8),true,(19413/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[629,
    595,
    11,
    628,
    28,
    21,
    9],⟨areaIndex (3,6,7),true,(532/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[630,
    596,
    12,
    629,
    27,
    20,
    24],⟨areaIndex (6,7,8),true,(55857/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[628,
    4,
    9,
    630,
    616,
    26,
    577],⟨areaIndex (4,5,6),true,(67727/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[626,
    590,
    613,
    625,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(15201/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,4,6),true,(15201/100000)⟩,
    ⟨areaIndex (4,5,6),true,(67727/500000)⟩,
    ⟨areaIndex (6,7,8),true,(55857/250000)⟩,
    ⟨areaIndex (3,6,7),true,(532/3125)⟩,
    ⟨areaIndex (2,6,8),true,(19413/100000)⟩,
    ⟨areaIndex (2,3,6),true,(16191/100000)⟩,
    ⟨areaIndex (1,6,8),true,(56963/500000)⟩,
    ⟨areaIndex (4,5,7),true,(130677/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[627,
    591,
    614,
    626,
    31,
    21,
    7],⟨areaIndex (4,6,7),true,(143867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[621,
    4,
    613,
    623,
    13,
    32],⟨areaIndex (0,4,6),true,(50459/500000)⟩⟩,
    .regular ⟨.polynomial 12,[634,
    13,
    8],⟨areaIndex (0,1,8),true,(43641/125000)⟩⟩,
    .regular ⟨.polynomial 13,[625,
    629,
    8],⟨areaIndex (0,2,3),true,(34791/100000)⟩⟩,
    .regular ⟨.polynomial 14,[630,
    15,
    8],⟨areaIndex (0,2,8),true,(107333/250000)⟩⟩,
    .regular ⟨.polynomial 15,[627,
    617,
    8],⟨areaIndex (0,3,7),true,(4453/12500)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    618,
    5],⟨areaIndex (0,4,7),true,(67557/200000)⟩⟩,
    .regular ⟨.polynomial 31,[619,
    18,
    9],⟨areaIndex (0,7,8),true,(45863/100000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,7,8),true,(45863/100000)⟩,
    ⟨areaIndex (0,4,7),true,(67557/200000)⟩,
    ⟨areaIndex (0,3,7),true,(4453/12500)⟩,
    ⟨areaIndex (0,2,8),true,(107333/250000)⟩,
    ⟨areaIndex (0,2,3),true,(34791/100000)⟩,
    ⟨areaIndex (0,1,8),true,(43641/125000)⟩,
    ⟨areaIndex (0,4,6),true,(50459/500000)⟩,
    ⟨areaIndex (4,6,7),true,(143867/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 34,[605,
    613,
    24],⟨areaIndex (1,3,5),true,(69937/250000)⟩⟩,
    .regular ⟨.polynomial 19,[606,
    608,
    10],⟨areaIndex (1,4,5),true,(160727/500000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    591,
    596],⟨areaIndex (4,7,8),true,(66653/250000)⟩⟩,
    .regular ⟨.polynomial 20,[576,
    606,
    5,
    619,
    636],⟨areaIndex (1,3,7),true,(105441/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[648,
    29,
    7,
    620,
    637],⟨areaIndex (1,2,8),true,(112797/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[578,
    30,
    5,
    621,
    638],⟨areaIndex (1,7,8),true,(2073/15625)⟩⟩,
    .regular ⟨.polynomial 21,[649,
    596,
    28,
    2,
    634],⟨areaIndex (1,3,8),true,(114437/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    28,
    8,
    610,
    635],⟨areaIndex (2,4,7),true,(26949/250000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,4,7),true,(26949/250000)⟩,
    ⟨areaIndex (1,3,8),true,(114437/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(2073/15625)⟩,
    ⟨areaIndex (1,2,8),true,(112797/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105441/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(66653/250000)⟩,
    ⟨areaIndex (1,4,5),true,(160727/500000)⟩,
    ⟨areaIndex (1,3,5),true,(69937/250000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 1,[12,
    602,
    28,
    34,
    635],⟨areaIndex (2,3,4),true,(187209/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[12,
    603,
    580,
    35,
    636],⟨areaIndex (2,4,8),true,(26057/125000)⟩⟩,
    .regular ⟨.polynomial 23,[14,
    600,
    32,
    613,
    638],⟨areaIndex (2,3,8),true,(12071/100000)⟩⟩,
    .regular ⟨.polynomial 29,[45,
    601,
    11,
    614,
    639],⟨areaIndex (2,7,8),true,(2763/25000)⟩⟩,
    .regular ⟨.polynomial 33,[642,
    21,
    634,
    20,
    595],⟨areaIndex (3,5,6),true,(46877/500000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    633,
    643,
    14,
    641],⟨areaIndex (0,4,6),true,(25231/250000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    604,
    16,
    608,
    609],⟨areaIndex (0,3,8),true,(273659/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    605,
    17,
    609,
    642],⟨areaIndex (3,4,7),true,(91469/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,4,7),true,(91469/500000)⟩,
    ⟨areaIndex (0,3,8),true,(273659/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(25231/250000)⟩,
    ⟨areaIndex (3,5,6),true,(46877/500000)⟩,
    ⟨areaIndex (2,7,8),true,(2763/25000)⟩,
    ⟨areaIndex (2,3,8),true,(12071/100000)⟩,
    ⟨areaIndex (2,4,8),true,(26057/125000)⟩,
    ⟨areaIndex (2,3,4),true,(187209/1000000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 3,[17,
    610,
    587,
    0,
    602],⟨areaIndex (0,3,4),true,(181911/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[647,
    17,
    2,
    637,
    645],⟨areaIndex (0,6,8),true,(71107/500000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    612,
    11,
    34,
    609],⟨areaIndex (1,3,4),true,(80899/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    606,
    17,
    613,
    615],⟨areaIndex (1,4,8),true,(228077/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    607,
    18,
    614,
    626],⟨areaIndex (3,4,5),true,(139019/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    591,
    608,
    627],⟨areaIndex (4,5,7),true,(65341/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[663,
    629,
    8,
    662,
    27,
    2],⟨areaIndex (1,6,8),true,(113933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[664,
    630,
    9,
    663,
    27,
    641,
    14],⟨areaIndex (2,3,6),true,(20239/125000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,3,6),true,(20239/125000)⟩,
    ⟨areaIndex (1,6,8),true,(113933/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(65341/500000)⟩,
    ⟨areaIndex (3,4,5),true,(139019/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(228077/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(80899/500000)⟩,
    ⟨areaIndex (0,6,8),true,(71107/500000)⟩,
    ⟨areaIndex (0,3,4),true,(181911/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[665,
    631,
    10,
    664,
    27,
    19,
    14],⟨areaIndex (2,6,8),true,(194159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[666,
    632,
    11,
    665,
    27,
    21,
    9],⟨areaIndex (3,6,7),true,(85121/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[667,
    633,
    12,
    666,
    26,
    20,
    23],⟨areaIndex (6,7,8),true,(4469/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[665,
    4,
    9,
    667,
    653,
    25,
    614],⟨areaIndex (4,5,6),true,(135459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[663,
    627,
    650,
    662,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(30403/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[664,
    628,
    651,
    663,
    30,
    21,
    7],⟨areaIndex (4,6,7),true,(71939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[658,
    4,
    650,
    660,
    13,
    31],⟨areaIndex (0,4,6),true,(100927/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[671,
    13,
    8],⟨areaIndex (0,1,8),true,(349147/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,1,8),true,(349147/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(100927/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71939/500000)⟩,
    ⟨areaIndex (3,4,6),true,(30403/200000)⟩,
    ⟨areaIndex (4,5,6),true,(135459/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(4469/20000)⟩,
    ⟨areaIndex (3,6,7),true,(85121/500000)⟩,
    ⟨areaIndex (2,6,8),true,(194159/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 13,[662,
    666,
    8],⟨areaIndex (0,2,3),true,(43489/125000)⟩⟩,
    .regular ⟨.polynomial 14,[667,
    15,
    8],⟨areaIndex (0,2,8),true,(429373/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[664,
    654,
    8],⟨areaIndex (0,3,7),true,(178121/500000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    655,
    5],⟨areaIndex (0,4,7),true,(67561/200000)⟩⟩,
    .regular ⟨.polynomial 31,[656,
    18,
    9],⟨areaIndex (0,7,8),true,(57333/125000)⟩⟩,
    .regular ⟨.polynomial 34,[642,
    650,
    24],⟨areaIndex (1,3,5),true,(139877/500000)⟩⟩,
    .regular ⟨.polynomial 19,[643,
    645,
    10],⟨areaIndex (1,4,5),true,(321459/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    628,
    633],⟨areaIndex (4,7,8),true,(266617/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (4,7,8),true,(266617/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(321459/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(139877/500000)⟩,
    ⟨areaIndex (0,7,8),true,(57333/125000)⟩,
    ⟨areaIndex (0,4,7),true,(67561/200000)⟩,
    ⟨areaIndex (0,3,7),true,(178121/500000)⟩,
    ⟨areaIndex (0,2,8),true,(429373/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(43489/125000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 20,[613,
    643,
    5,
    656,
    651],⟨areaIndex (0,2,7),true,(55231/500000)⟩⟩,
    .regular ⟨.polynomial 26,[685,
    29,
    7,
    657,
    674],⟨areaIndex (1,2,8),true,(112807/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[615,
    30,
    5,
    658,
    675],⟨areaIndex (1,7,8),true,(132683/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[686,
    633,
    28,
    39,
    671],⟨areaIndex (1,3,8),true,(57219/500000)⟩⟩,
    .regular ⟨.polynomial 22,[3,
    28,
    8,
    647,
    672],⟨areaIndex (2,4,7),true,(107801/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[12,
    639,
    28,
    34,
    672],⟨areaIndex (2,3,4),true,(93607/500000)⟩⟩,
    .regular ⟨.polynomial 28,[12,
    640,
    617,
    35,
    673],⟨areaIndex (2,4,8),true,(104237/500000)⟩⟩,
    .regular ⟨.polynomial 23,[14,
    637,
    32,
    650,
    675],⟨areaIndex (2,3,8),true,(15089/125000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,3,8),true,(15089/125000)⟩,
    ⟨areaIndex (2,4,8),true,(104237/500000)⟩,
    ⟨areaIndex (2,3,4),true,(93607/500000)⟩,
    ⟨areaIndex (2,4,7),true,(107801/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(57219/500000)⟩,
    ⟨areaIndex (1,7,8),true,(132683/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(112807/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(55231/500000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 29,[7,
    638,
    11,
    651,
    676],⟨areaIndex (2,7,8),true,(110527/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[679,
    21,
    671,
    20,
    632],⟨areaIndex (3,5,6),true,(93757/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    670,
    680,
    14,
    678],⟨areaIndex (0,4,6),true,(100931/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    641,
    16,
    645,
    646],⟨areaIndex (0,3,8),true,(4276/15625)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    642,
    17,
    646,
    679],⟨areaIndex (3,4,7),true,(182941/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[17,
    647,
    624,
    0,
    639],⟨areaIndex (0,3,4),true,(1137/6250)⟩⟩,
    .regular ⟨.polynomial 4,[684,
    17,
    2,
    674,
    682],⟨areaIndex (0,6,8),true,(142221/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    649,
    11,
    34,
    646],⟨areaIndex (1,3,4),true,(80901/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (1,3,4),true,(80901/500000)⟩,
    ⟨areaIndex (0,6,8),true,(142221/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(1137/6250)⟩,
    ⟨areaIndex (3,4,7),true,(182941/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(4276/15625)⟩,
    ⟨areaIndex (0,4,6),true,(100931/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(93757/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(110527/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 6,[0,
    643,
    17,
    650,
    652],⟨areaIndex (1,4,8),true,(228081/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    644,
    18,
    651,
    663],⟨areaIndex (3,4,5),true,(69511/500000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    628,
    645,
    664],⟨areaIndex (4,5,7),true,(65343/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[700,
    666,
    8,
    699,
    27,
    2],⟨areaIndex (1,6,8),true,(56969/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[701,
    667,
    9,
    700,
    27,
    678,
    14],⟨areaIndex (2,3,6),true,(161913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[702,
    668,
    10,
    701,
    27,
    19,
    14],⟨areaIndex (2,6,8),true,(194177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[703,
    669,
    11,
    702,
    27,
    58,
    9],⟨areaIndex (3,6,7),true,(170243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[704,
    670,
    12,
    703,
    26,
    20,
    23],⟨areaIndex (6,7,8),true,(44693/200000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (6,7,8),true,(44693/200000)⟩,
    ⟨areaIndex (3,6,7),true,(170243/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(194177/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(161913/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(56969/500000)⟩,
    ⟨areaIndex (4,5,7),true,(65343/500000)⟩,
    ⟨areaIndex (3,4,5),true,(69511/500000)⟩,
    ⟨areaIndex (1,4,8),true,(228081/1000000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[702,
    4,
    9,
    704,
    690,
    25,
    651],⟨areaIndex (4,5,6),true,(67731/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[700,
    664,
    687,
    699,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(152019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[701,
    665,
    688,
    700,
    30,
    21,
    7],⟨areaIndex (4,6,7),true,(28777/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[695,
    4,
    687,
    697,
    13,
    31],⟨areaIndex (0,4,6),true,(100933/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[708,
    13,
    8],⟨areaIndex (0,1,8),true,(349159/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[699,
    703,
    8],⟨areaIndex (0,2,3),true,(347913/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[704,
    15,
    8],⟨areaIndex (0,2,8),true,(214699/500000)⟩⟩,
    .regular ⟨.polynomial 15,[701,
    691,
    8],⟨areaIndex (0,3,7),true,(356243/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,3,7),true,(356243/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(214699/500000)⟩,
    ⟨areaIndex (0,2,3),true,(347913/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(349159/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(100933/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(28777/200000)⟩,
    ⟨areaIndex (3,4,6),true,(152019/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(67731/500000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 17,[4,
    692,
    5],⟨areaIndex (0,4,7),true,(168909/500000)⟩⟩,
    .regular ⟨.polynomial 31,[693,
    18,
    9],⟨areaIndex (0,7,8),true,(229343/500000)⟩⟩,
    .regular ⟨.polynomial 34,[679,
    687,
    24],⟨areaIndex (1,3,5),true,(279757/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[680,
    682,
    10],⟨areaIndex (1,4,5),true,(160731/500000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    665,
    670],⟨areaIndex (4,7,8),true,(13331/50000)⟩⟩,
    .regular ⟨.polynomial 20,[650,
    680,
    5,
    693,
    710],⟨areaIndex (1,3,7),true,(52721/500000)⟩⟩,
    .regular ⟨.polynomial 26,[722,
    29,
    7,
    694,
    711],⟨areaIndex (1,2,8),true,(56407/500000)⟩⟩,
    .regular ⟨.polynomial 32,[652,
    30,
    5,
    695,
    712],⟨areaIndex (1,7,8),true,(13269/100000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (1,7,8),true,(13269/100000)⟩,
    ⟨areaIndex (1,2,8),true,(56407/500000)⟩,
    ⟨areaIndex (1,3,7),true,(52721/500000)⟩,
    ⟨areaIndex (4,7,8),true,(13331/50000)⟩,
    ⟨areaIndex (1,4,5),true,(160731/500000)⟩,
    ⟨areaIndex (1,3,5),true,(279757/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(229343/500000)⟩,
    ⟨areaIndex (0,4,7),true,(168909/500000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 21,[723,
    670,
    28,
    2,
    708],⟨areaIndex (1,3,8),true,(2861/25000)⟩⟩,
    .regular ⟨.polynomial 22,[40,
    28,
    8,
    684,
    709],⟨areaIndex (2,4,7),true,(26951/250000)⟩⟩,
    .regular ⟨.polynomial 1,[12,
    676,
    28,
    34,
    709],⟨areaIndex (2,3,4),true,(11701/62500)⟩⟩,
    .regular ⟨.polynomial 28,[12,
    677,
    654,
    35,
    710],⟨areaIndex (2,4,8),true,(104243/500000)⟩⟩,
    .regular ⟨.polynomial 23,[14,
    674,
    32,
    687,
    712],⟨areaIndex (2,3,8),true,(120713/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[44,
    675,
    11,
    688,
    713],⟨areaIndex (2,7,8),true,(110531/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[716,
    21,
    708,
    20,
    669],⟨areaIndex (3,5,6),true,(93759/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    707,
    717,
    14,
    715],⟨areaIndex (0,4,6),true,(20187/200000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,4,6),true,(20187/200000)⟩,
    ⟨areaIndex (3,5,6),true,(93759/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(110531/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(120713/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(104243/500000)⟩,
    ⟨areaIndex (2,3,4),true,(11701/62500)⟩,
    ⟨areaIndex (2,4,7),true,(26951/250000)⟩,
    ⟨areaIndex (1,3,8),true,(2861/25000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 2,[34,
    678,
    16,
    682,
    683],⟨areaIndex (0,3,8),true,(273667/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    679,
    17,
    683,
    716],⟨areaIndex (3,4,7),true,(91471/500000)⟩⟩,
    .regular ⟨.polynomial 3,[17,
    684,
    661,
    0,
    676],⟨areaIndex (0,3,4),true,(90963/500000)⟩⟩,
    .regular ⟨.polynomial 4,[721,
    17,
    2,
    711,
    719],⟨areaIndex (0,6,8),true,(71113/500000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    686,
    11,
    34,
    683],⟨areaIndex (1,3,4),true,(32361/200000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    680,
    17,
    687,
    689],⟨areaIndex (1,4,8),true,(57021/250000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    681,
    18,
    688,
    700],⟨areaIndex (3,4,5),true,(139023/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    18,
    665,
    682,
    701],⟨areaIndex (4,5,7),true,(130689/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (4,5,7),true,(130689/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(139023/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(57021/250000)⟩,
    ⟨areaIndex (1,3,4),true,(32361/200000)⟩,
    ⟨areaIndex (0,6,8),true,(71113/500000)⟩,
    ⟨areaIndex (0,3,4),true,(90963/500000)⟩,
    ⟨areaIndex (3,4,7),true,(91471/500000)⟩,
    ⟨areaIndex (0,3,8),true,(273667/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[737,
    703,
    8,
    736,
    27,
    2],⟨areaIndex (1,6,8),true,(113941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[738,
    704,
    9,
    737,
    27,
    715,
    14],⟨areaIndex (2,3,6),true,(80957/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[739,
    705,
    10,
    738,
    27,
    19,
    14],⟨areaIndex (2,6,8),true,(48547/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[740,
    706,
    11,
    739,
    27,
    21,
    9],⟨areaIndex (3,6,7),true,(42561/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[741,
    707,
    12,
    740,
    26,
    20,
    23],⟨areaIndex (6,7,8),true,(111737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[739,
    4,
    9,
    741,
    727,
    25,
    688],⟨areaIndex (4,5,6),true,(16933/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[737,
    701,
    724,
    736,
    11,
    19,
    7],⟨areaIndex (3,4,6),true,(152021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[738,
    702,
    725,
    737,
    30,
    21,
    7],⟨areaIndex (4,6,7),true,(14389/100000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (4,6,7),true,(14389/100000)⟩,
    ⟨areaIndex (3,4,6),true,(152021/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(16933/125000)⟩,
    ⟨areaIndex (6,7,8),true,(111737/500000)⟩,
    ⟨areaIndex (3,6,7),true,(42561/250000)⟩,
    ⟨areaIndex (2,6,8),true,(48547/250000)⟩,
    ⟨areaIndex (2,3,6),true,(80957/500000)⟩,
    ⟨areaIndex (1,6,8),true,(113941/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[732,
    4,
    724,
    734,
    13,
    31],⟨areaIndex (0,4,6),true,(12617/125000)⟩⟩,
    .regular ⟨.polynomial 12,[745,
    13,
    8],⟨areaIndex (0,1,8),true,(349167/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[736,
    740,
    8],⟨areaIndex (0,2,3),true,(173957/500000)⟩⟩,
    .regular ⟨.polynomial 14,[741,
    15,
    8],⟨areaIndex (0,2,8),true,(214707/500000)⟩⟩,
    .regular ⟨.polynomial 15,[738,
    728,
    8],⟨areaIndex (0,3,7),true,(89061/250000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    729,
    5],⟨areaIndex (0,4,7),true,(168913/500000)⟩⟩,
    .regular ⟨.polynomial 31,[730,
    18,
    9],⟨areaIndex (0,7,8),true,(4587/10000)⟩⟩,
    .regular ⟨.polynomial 34,[716,
    724,
    24],⟨areaIndex (1,3,5),true,(279759/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (1,3,5),true,(279759/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(4587/10000)⟩,
    ⟨areaIndex (0,4,7),true,(168913/500000)⟩,
    ⟨areaIndex (0,3,7),true,(89061/250000)⟩,
    ⟨areaIndex (0,2,8),true,(214707/500000)⟩,
    ⟨areaIndex (0,2,3),true,(173957/500000)⟩,
    ⟨areaIndex (0,1,8),true,(349167/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(12617/125000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 19,[717,
    719,
    10],⟨areaIndex (1,4,5),true,(40183/125000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    702,
    707],⟨areaIndex (4,7,8),true,(266621/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[758,
    28,
    6,
    730,
    747],⟨areaIndex (1,2,8),true,(56409/500000)⟩⟩,
    .regular ⟨.polynomial 32,[688,
    29,
    4,
    731,
    748],⟨areaIndex (1,7,8),true,(66347/500000)⟩⟩,
    .regular ⟨.polynomial 21,[759,
    706,
    27,
    38,
    744],⟨areaIndex (1,3,8),true,(114441/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[76,
    27,
    7,
    720,
    745],⟨areaIndex (2,4,7),true,(53903/500000)⟩⟩,
    .regular ⟨.polynomial 28,[10,
    712,
    689,
    33,
    745],⟨areaIndex (2,4,8),true,(208493/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    709,
    30,
    722,
    747],⟨areaIndex (2,3,8),true,(60357/500000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,3,8),true,(60357/500000)⟩,
    ⟨areaIndex (2,4,8),true,(208493/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(53903/500000)⟩,
    ⟨areaIndex (1,3,8),true,(114441/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(66347/500000)⟩,
    ⟨areaIndex (1,2,8),true,(56409/500000)⟩,
    ⟨areaIndex (4,7,8),true,(266621/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(40183/125000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 29,[79,
    710,
    9,
    723,
    748],⟨areaIndex (2,7,8),true,(55267/500000)⟩⟩,
    .regular ⟨.polynomial 33,[751,
    19,
    743,
    18,
    704],⟨areaIndex (3,5,6),true,(293/3125)⟩⟩,
    .regular ⟨.polynomial 30,[31,
    742,
    752,
    12,
    750],⟨areaIndex (0,4,6),true,(50469/500000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    713,
    14,
    717,
    718],⟨areaIndex (0,3,8),true,(273669/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[33,
    714,
    15,
    718,
    751],⟨areaIndex (3,4,7),true,(5717/31250)⟩⟩,
    .regular ⟨.polynomial 3,[15,
    719,
    696,
    0,
    711],⟨areaIndex (0,3,4),true,(18193/100000)⟩⟩,
    .regular ⟨.polynomial 4,[756,
    15,
    2,
    746,
    754],⟨areaIndex (0,6,8),true,(142229/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    721,
    10,
    32,
    718],⟨areaIndex (1,3,4),true,(80903/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (1,3,4),true,(80903/500000)⟩,
    ⟨areaIndex (0,6,8),true,(142229/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(18193/100000)⟩,
    ⟨areaIndex (3,4,7),true,(5717/31250)⟩,
    ⟨areaIndex (0,3,8),true,(273669/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(50469/500000)⟩,
    ⟨areaIndex (3,5,6),true,(293/3125)⟩,
    ⟨areaIndex (2,7,8),true,(55267/500000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 6,[0,
    715,
    15,
    722,
    724],⟨areaIndex (1,4,8),true,(45617/200000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    716,
    16,
    723,
    735],⟨areaIndex (3,4,5),true,(8689/62500)⟩⟩,
    .regular ⟨.polynomial 24,[17,
    16,
    700,
    717,
    736],⟨areaIndex (4,5,7),true,(13069/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[772,
    738,
    8,
    771,
    25,
    2],⟨areaIndex (1,6,8),true,(113943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[773,
    739,
    9,
    772,
    24,
    17,
    13],⟨areaIndex (2,6,8),true,(38839/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[774,
    740,
    10,
    773,
    24,
    55,
    8],⟨areaIndex (3,6,7),true,(34049/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[775,
    741,
    11,
    774,
    23,
    18,
    20],⟨areaIndex (6,7,8),true,(223479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[773,
    3,
    8,
    775,
    761,
    22,
    722],⟨areaIndex (4,5,6),true,(27093/200000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (4,5,6),true,(27093/200000)⟩,
    ⟨areaIndex (6,7,8),true,(223479/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(34049/200000)⟩,
    ⟨areaIndex (2,6,8),true,(38839/200000)⟩,
    ⟨areaIndex (1,6,8),true,(113943/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(13069/100000)⟩,
    ⟨areaIndex (3,4,5),true,(8689/62500)⟩,
    ⟨areaIndex (1,4,8),true,(45617/200000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[771,
    735,
    758,
    770,
    26,
    18,
    5],⟨areaIndex (4,6,7),true,(35973/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[765,
    3,
    757,
    767,
    11,
    27],⟨areaIndex (0,4,6),true,(100939/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[778,
    11,
    6],⟨areaIndex (0,1,8),true,(87293/250000)⟩⟩,
    .regular ⟨.polynomial 14,[773,
    12,
    6],⟨areaIndex (0,2,8),true,(26839/62500)⟩⟩,
    .regular ⟨.polynomial 15,[770,
    760,
    6],⟨areaIndex (0,3,7),true,(71249/200000)⟩⟩,
    .regular ⟨.polynomial 17,[3,
    761,
    4],⟨areaIndex (0,4,7),true,(337831/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[762,
    15,
    7],⟨areaIndex (0,7,8),true,(114677/250000)⟩⟩,
    .regular ⟨.polynomial 34,[748,
    756,
    21],⟨areaIndex (1,3,5),true,(3497/12500)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (1,3,5),true,(3497/12500)⟩,
    ⟨areaIndex (0,7,8),true,(114677/250000)⟩,
    ⟨areaIndex (0,4,7),true,(337831/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(71249/200000)⟩,
    ⟨areaIndex (0,2,8),true,(26839/62500)⟩,
    ⟨areaIndex (0,1,8),true,(87293/250000)⟩,
    ⟨areaIndex (0,4,6),true,(100939/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(35973/250000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 19,[749,
    751,
    8],⟨areaIndex (1,4,5),true,(64293/200000)⟩⟩,
    .regular ⟨.polynomial 25,[20,
    734,
    739],⟨areaIndex (4,7,8),true,(266623/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[790,
    25,
    6,
    762,
    779],⟨areaIndex (1,2,8),true,(112821/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[720,
    26,
    4,
    763,
    780],⟨areaIndex (1,7,8),true,(132697/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[788,
    19,
    9,
    755,
    789],⟨areaIndex (1,6,8),true,(14243/125000)⟩⟩,
    .regular ⟨.polynomial 22,[108,
    24,
    7,
    752,
    777],⟨areaIndex (2,4,7),true,(3369/31250)⟩⟩,
    .regular ⟨.polynomial 28,[10,
    744,
    721,
    30,
    777],⟨areaIndex (2,4,8),true,(208497/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[110,
    741,
    8,
    754,
    779],⟨areaIndex (2,7,8),true,(22107/200000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (2,7,8),true,(22107/200000)⟩,
    ⟨areaIndex (2,4,8),true,(208497/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(3369/31250)⟩,
    ⟨areaIndex (1,6,8),true,(14243/125000)⟩,
    ⟨areaIndex (1,7,8),true,(132697/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(112821/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(266623/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(64293/200000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 30,[26,
    772,
    782,
    10,
    780],⟨areaIndex (0,4,6),true,(5047/50000)⟩⟩,
    .regular ⟨.polynomial 2,[27,
    743,
    12,
    747,
    748],⟨areaIndex (0,3,8),true,(27367/100000)⟩⟩,
    .regular ⟨.polynomial 2,[28,
    744,
    13,
    748,
    781],⟨areaIndex (3,4,7),true,(36589/200000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    749,
    726,
    0,
    741],⟨areaIndex (0,3,4),true,(181933/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[786,
    13,
    2,
    776,
    784],⟨areaIndex (0,6,8),true,(142231/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    751,
    40,
    27,
    748],⟨areaIndex (1,3,4),true,(161807/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    745,
    13,
    752,
    754],⟨areaIndex (1,4,8),true,(114043/500000)⟩⟩,
    .regular ⟨.polynomial 6,[1,
    746,
    14,
    753,
    765],⟨areaIndex (3,4,5),true,(5561/40000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (3,4,5),true,(5561/40000)⟩,
    ⟨areaIndex (1,4,8),true,(114043/500000)⟩,
    ⟨areaIndex (1,3,4),true,(161807/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(142231/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(181933/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(36589/200000)⟩,
    ⟨areaIndex (0,3,8),true,(27367/100000)⟩,
    ⟨areaIndex (0,4,6),true,(5047/50000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 24,[15,
    14,
    730,
    747,
    766],⟨areaIndex (4,5,7),true,(130691/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[6,
    746,
    753,
    15,
    754],⟨areaIndex (4,7,9),true,(49929/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[803,
    769,
    9,
    802,
    22,
    15,
    11],⟨areaIndex (2,6,8),true,(971/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[804,
    770,
    10,
    803,
    20,
    15,
    17],⟨areaIndex (6,7,8),true,(223483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[802,
    15,
    7,
    804,
    790,
    19,
    751],⟨areaIndex (4,5,6),true,(67733/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[800,
    764,
    787,
    799,
    23,
    15,
    4],⟨areaIndex (4,6,7),true,(28779/200000)⟩⟩,
    .regular ⟨.polynomial 14,[800,
    9,
    3],⟨areaIndex (0,2,8),true,(429431/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[14,
    787,
    1],⟨areaIndex (0,4,7),true,(67567/200000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,4,7),true,(67567/200000)⟩,
    ⟨areaIndex (0,2,8),true,(429431/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(28779/200000)⟩,
    ⟨areaIndex (4,5,6),true,(67733/500000)⟩,
    ⟨areaIndex (6,7,8),true,(223483/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(971/5000)⟩,
    ⟨areaIndex (4,7,9),true,(49929/500000)⟩,
    ⟨areaIndex (4,5,7),true,(130691/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 31,[788,
    11,
    4],⟨areaIndex (0,7,8),true,(229357/500000)⟩⟩,
    .regular ⟨.polynomial 19,[774,
    776,
    4],⟨areaIndex (1,4,5),true,(160733/500000)⟩⟩,
    .regular ⟨.polynomial 25,[15,
    759,
    764],⟨areaIndex (4,7,8),true,(4166/15625)⟩⟩,
    .regular ⟨.polynomial 26,[815,
    19,
    4,
    787,
    804],⟨areaIndex (1,2,8),true,(112823/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[745,
    20,
    3,
    788,
    805],⟨areaIndex (1,7,8),true,(132699/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[132,
    18,
    5,
    776,
    801],⟨areaIndex (2,4,7),true,(107809/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[67,
    768,
    18,
    54,
    801],⟨areaIndex (2,3,4),true,(9361/50000)⟩⟩,
    .regular ⟨.polynomial 28,[8,
    769,
    746,
    55,
    802],⟨areaIndex (2,4,8),true,(417/2000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (2,4,8),true,(417/2000)⟩,
    ⟨areaIndex (2,3,4),true,(9361/50000)⟩,
    ⟨areaIndex (2,4,7),true,(107809/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(132699/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(112823/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(4166/15625)⟩,
    ⟨areaIndex (1,4,5),true,(160733/500000)⟩,
    ⟨areaIndex (0,7,8),true,(229357/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 29,[135,
    766,
    7,
    779,
    804],⟨areaIndex (2,7,8),true,(13817/125000)⟩⟩,
    .regular ⟨.polynomial 30,[21,
    797,
    807,
    9,
    805],⟨areaIndex (0,4,6),true,(100941/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[22,
    768,
    37,
    772,
    773],⟨areaIndex (0,3,8),true,(273671/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[11,
    773,
    750,
    24,
    765],⟨areaIndex (0,3,4),true,(90967/500000)⟩⟩,
    .regular ⟨.polynomial 4,[810,
    11,
    1,
    800,
    808],⟨areaIndex (0,6,8),true,(17779/125000)⟩⟩,
    .regular ⟨.polynomial 24,[11,
    10,
    751,
    768,
    787],⟨areaIndex (4,5,7),true,(32673/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[823,
    789,
    4,
    822,
    75,
    800,
    7],⟨areaIndex (2,3,6),true,(32383/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[824,
    790,
    5,
    823,
    16,
    11,
    7],⟨areaIndex (2,6,8),true,(194203/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (2,6,8),true,(194203/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(32383/200000)⟩,
    ⟨areaIndex (4,5,7),true,(32673/250000)⟩,
    ⟨areaIndex (0,6,8),true,(17779/125000)⟩,
    ⟨areaIndex (0,3,4),true,(90967/500000)⟩,
    ⟨areaIndex (0,3,8),true,(273671/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(100941/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(13817/125000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[825,
    791,
    6,
    824,
    15,
    11,
    13],⟨areaIndex (6,7,8),true,(111743/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[823,
    36,
    4,
    825,
    811,
    15,
    772],⟨areaIndex (4,5,6),true,(135467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[821,
    785,
    808,
    820,
    18,
    12,
    4],⟨areaIndex (4,6,7),true,(17987/125000)⟩⟩,
    .regular ⟨.polynomial 12,[827,
    6,
    38],⟨areaIndex (0,1,8),true,(43647/125000)⟩⟩,
    .regular ⟨.polynomial 13,[818,
    822,
    5],⟨areaIndex (0,2,3),true,(69583/200000)⟩⟩,
    .regular ⟨.polynomial 14,[823,
    8,
    5],⟨areaIndex (0,2,8),true,(85887/200000)⟩⟩,
    .regular ⟨.polynomial 17,[12,
    810,
    3],⟨areaIndex (0,4,7),true,(337837/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[811,
    10,
    6],⟨areaIndex (0,7,8),true,(229359/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,7,8),true,(229359/500000)⟩,
    ⟨areaIndex (0,4,7),true,(337837/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(85887/200000)⟩,
    ⟨areaIndex (0,2,3),true,(69583/200000)⟩,
    ⟨areaIndex (0,1,8),true,(43647/125000)⟩,
    ⟨areaIndex (4,6,7),true,(17987/125000)⟩,
    ⟨areaIndex (4,5,6),true,(135467/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(111743/500000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.polynomial 19,[797,
    799,
    6],⟨areaIndex (1,4,5),true,(321467/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[837,
    16,
    3,
    809,
    826],⟨areaIndex (1,2,8),true,(14103/125000)⟩⟩,
    .regular ⟨.polynomial 32,[767,
    17,
    2,
    810,
    827],⟨areaIndex (1,7,8),true,(1327/10000)⟩⟩,
    .regular ⟨.polynomial 21,[838,
    785,
    16,
    117,
    823],⟨areaIndex (1,3,8),true,(57221/500000)⟩⟩,
    .regular ⟨.polynomial 35,[836,
    37,
    8,
    803,
    837],⟨areaIndex (1,6,8),true,(22789/200000)⟩⟩,
    .regular ⟨.polynomial 1,[8,
    791,
    17,
    77,
    824],⟨areaIndex (2,3,4),true,(187221/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[8,
    792,
    769,
    78,
    825],⟨areaIndex (2,4,8),true,(104251/500000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    789,
    20,
    802,
    827],⟨areaIndex (2,3,8),true,(24143/200000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (2,3,8),true,(24143/200000)⟩,
    ⟨areaIndex (2,4,8),true,(104251/500000)⟩,
    ⟨areaIndex (2,3,4),true,(187221/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(22789/200000)⟩,
    ⟨areaIndex (1,3,8),true,(57221/500000)⟩,
    ⟨areaIndex (1,7,8),true,(1327/10000)⟩,
    ⟨areaIndex (1,2,8),true,(14103/125000)⟩,
    ⟨areaIndex (1,4,5),true,(321467/1000000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.polynomial 29,[159,
    790,
    8,
    803,
    828],⟨areaIndex (2,7,8),true,(110537/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[21,
    821,
    831,
    10,
    829],⟨areaIndex (0,4,6),true,(50471/500000)⟩⟩,
    .regular ⟨.polynomial 4,[832,
    10,
    23,
    822,
    830],⟨areaIndex (0,6,8),true,(142233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[844,
    810,
    1,
    843,
    13,
    9,
    4],⟨areaIndex (2,6,8),true,(38841/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[845,
    811,
    2,
    844,
    12,
    9,
    33],⟨areaIndex (6,7,8),true,(223487/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[839,
    2,
    1],⟨areaIndex (0,2,8),true,(214719/500000)⟩⟩,
    .regular ⟨.polynomial 17,[4,
    826,
    19],⟨areaIndex (0,4,7),true,(168919/500000)⟩⟩,
    .regular ⟨.polynomial 31,[827,
    4,
    2],⟨areaIndex (0,7,8),true,(2867/6250)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (0,7,8),true,(2867/6250)⟩,
    ⟨areaIndex (0,4,7),true,(168919/500000)⟩,
    ⟨areaIndex (0,2,8),true,(214719/500000)⟩,
    ⟨areaIndex (6,7,8),true,(223487/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(38841/200000)⟩,
    ⟨areaIndex (0,6,8),true,(142233/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(50471/500000)⟩,
    ⟨areaIndex (2,7,8),true,(110537/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 26,[852,
    7,
    2,
    824,
    841],⟨areaIndex (1,2,8),true,(4513/40000)⟩⟩,
    .regular ⟨.polynomial 32,[782,
    8,
    1,
    825,
    842],⟨areaIndex (1,7,8),true,(132701/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[4,
    804,
    781,
    10,
    837],⟨areaIndex (2,4,8),true,(26063/125000)⟩⟩,
    .regular ⟨.polynomial 29,[170,
    801,
    3,
    814,
    839],⟨areaIndex (2,7,8),true,(55269/500000)⟩⟩,
    .regular ⟨.polynomial 3,[5,
    806,
    783,
    57,
    798],⟨areaIndex (0,3,4),true,(11371/62500)⟩⟩,
    .regular ⟨.polynomial 4,[843,
    5,
    34,
    833,
    841],⟨areaIndex (0,6,8),true,(71117/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[855,
    821,
    12,
    854,
    8,
    5,
    3],⟨areaIndex (2,6,8),true,(97103/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[856,
    822,
    13,
    855,
    7,
    5,
    44],⟨areaIndex (6,7,8),true,(3492/15625)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (6,7,8),true,(3492/15625)⟩,
    ⟨areaIndex (2,6,8),true,(97103/500000)⟩,
    ⟨areaIndex (0,6,8),true,(71117/500000)⟩,
    ⟨areaIndex (0,3,4),true,(11371/62500)⟩,
    ⟨areaIndex (2,7,8),true,(55269/500000)⟩,
    ⟨areaIndex (2,4,8),true,(26063/125000)⟩,
    ⟨areaIndex (1,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(4513/40000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[851,
    815,
    838,
    850,
    3,
    18,
    56],⟨areaIndex (3,4,6),true,(6081/40000)⟩⟩,
    .regular ⟨.polynomial 12,[857,
    3,
    20],⟨areaIndex (0,1,8),true,(349179/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[852,
    4,
    3],⟨areaIndex (0,2,8),true,(1342/3125)⟩⟩,
    .regular ⟨.polynomial 31,[839,
    5,
    3],⟨areaIndex (0,7,8),true,(229361/500000)⟩⟩,
    .regular ⟨.polynomial 28,[1,
    814,
    791,
    20,
    847],⟨areaIndex (2,4,8),true,(41701/200000)⟩⟩,
    .regular ⟨.polynomial 33,[851,
    35,
    843,
    4,
    804],⟨areaIndex (3,5,6),true,(93763/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[9,
    812,
    81,
    816,
    849],⟨areaIndex (3,4,7),true,(91473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[864,
    830,
    21,
    863,
    4,
    14,
    2],⟨areaIndex (2,6,8),true,(194207/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (2,6,8),true,(194207/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(91473/500000)⟩,
    ⟨areaIndex (3,5,6),true,(93763/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(41701/200000)⟩,
    ⟨areaIndex (0,7,8),true,(229361/500000)⟩,
    ⟨areaIndex (0,2,8),true,(1342/3125)⟩,
    ⟨areaIndex (0,1,8),true,(349179/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(6081/40000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[865,
    831,
    22,
    864,
    83,
    146,
    1],⟨areaIndex (3,6,7),true,(85123/500000)⟩⟩,
    .regular ⟨.polynomial 14,[859,
    11,
    1],⟨areaIndex (0,2,8),true,(429441/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[856,
    846,
    1],⟨areaIndex (0,3,7),true,(178123/500000)⟩⟩,
    .regular ⟨.polynomial 34,[832,
    840,
    5],⟨areaIndex (1,3,5),true,(279763/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[5,
    817,
    822],⟨areaIndex (4,7,8),true,(2133/8000)⟩⟩,
    .regular ⟨.polynomial 20,[802,
    832,
    2,
    845,
    840],⟨areaIndex (0,2,7),true,(110463/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[0,
    7,
    23,
    833,
    858],⟨areaIndex (2,4,7),true,(10781/100000)⟩⟩,
    .regular ⟨.polynomial 2,[18,
    821,
    4,
    825,
    826],⟨areaIndex (0,3,8),true,(34209/125000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (0,3,8),true,(34209/125000)⟩,
    ⟨areaIndex (2,4,7),true,(10781/100000)⟩,
    ⟨areaIndex (0,2,7),true,(110463/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(2133/8000)⟩,
    ⟨areaIndex (1,3,5),true,(279763/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(178123/500000)⟩,
    ⟨areaIndex (0,2,8),true,(429441/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(85123/500000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 5,[4,
    826,
    36,
    72,
    823],⟨areaIndex (1,3,4),true,(161809/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    820,
    40,
    827,
    839],⟨areaIndex (3,4,5),true,(69513/500000)⟩⟩,
    .regular ⟨.polynomial 24,[41,
    5,
    804,
    821,
    840],⟨areaIndex (4,5,7),true,(130693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[876,
    842,
    33,
    875,
    5,
    851,
    4],⟨areaIndex (2,6,7),true,(9937/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[871,
    835,
    858,
    870,
    29,
    5,
    1],⟨areaIndex (4,6,7),true,(143897/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[35,
    857,
    0],⟨areaIndex (0,4,7),true,(337839/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,4,7),true,(337839/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(143897/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(9937/100000)⟩,
    ⟨areaIndex (4,5,7),true,(130693/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(69513/500000)⟩,
    ⟨areaIndex (1,3,4),true,(161809/1000000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def bounds : List Endpoint := state102

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage121Coordinates.final_holds S ht hg
  have hs := Context45.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed60 S ht hg hbox hs,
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
      clause34_holds S hs,
      clause35_holds S hs,
      clause36_holds S hs,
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
  have h47 := replayFast_sound hs S.domain.area_vars hc h46 checked46
  have h48 := replayFast_sound hs S.domain.area_vars hc h47 checked47
  have h49 := replayFast_sound hs S.domain.area_vars hc h48 checked48
  have h50 := replayFast_sound hs S.domain.area_vars hc h49 checked49
  have h51 := replayFast_sound hs S.domain.area_vars hc h50 checked50
  have h52 := replayFast_sound hs S.domain.area_vars hc h51 checked51
  have h53 := replayFast_sound hs S.domain.area_vars hc h52 checked52
  have h54 := replayFast_sound hs S.domain.area_vars hc h53 checked53
  have h55 := replayFast_sound hs S.domain.area_vars hc h54 checked54
  have h56 := replayFast_sound hs S.domain.area_vars hc h55 checked55
  have h57 := replayFast_sound hs S.domain.area_vars hc h56 checked56
  have h58 := replayFast_sound hs S.domain.area_vars hc h57 checked57
  have h59 := replayFast_sound hs S.domain.area_vars hc h58 checked58
  have h60 := replayFast_sound hs S.domain.area_vars hc h59 checked59
  have h61 := replayFast_sound hs S.domain.area_vars hc h60 checked60
  have h62 := replayFast_sound hs S.domain.area_vars hc h61 checked61
  have h63 := replayFast_sound hs S.domain.area_vars hc h62 checked62
  have h64 := replayFast_sound hs S.domain.area_vars hc h63 checked63
  have h65 := replayFast_sound hs S.domain.area_vars hc h64 checked64
  have h66 := replayFast_sound hs S.domain.area_vars hc h65 checked65
  have h67 := replayFast_sound hs S.domain.area_vars hc h66 checked66
  have h68 := replayFast_sound hs S.domain.area_vars hc h67 checked67
  have h69 := replayFast_sound hs S.domain.area_vars hc h68 checked68
  have h70 := replayFast_sound hs S.domain.area_vars hc h69 checked69
  have h71 := replayFast_sound hs S.domain.area_vars hc h70 checked70
  have h72 := replayFast_sound hs S.domain.area_vars hc h71 checked71
  have h73 := replayFast_sound hs S.domain.area_vars hc h72 checked72
  have h74 := replayFast_sound hs S.domain.area_vars hc h73 checked73
  have h75 := replayFast_sound hs S.domain.area_vars hc h74 checked74
  have h76 := replayFast_sound hs S.domain.area_vars hc h75 checked75
  have h77 := replayFast_sound hs S.domain.area_vars hc h76 checked76
  have h78 := replayFast_sound hs S.domain.area_vars hc h77 checked77
  have h79 := replayFast_sound hs S.domain.area_vars hc h78 checked78
  have h80 := replayFast_sound hs S.domain.area_vars hc h79 checked79
  have h81 := replayFast_sound hs S.domain.area_vars hc h80 checked80
  have h82 := replayFast_sound hs S.domain.area_vars hc h81 checked81
  have h83 := replayFast_sound hs S.domain.area_vars hc h82 checked82
  have h84 := replayFast_sound hs S.domain.area_vars hc h83 checked83
  have h85 := replayFast_sound hs S.domain.area_vars hc h84 checked84
  have h86 := replayFast_sound hs S.domain.area_vars hc h85 checked85
  have h87 := replayFast_sound hs S.domain.area_vars hc h86 checked86
  have h88 := replayFast_sound hs S.domain.area_vars hc h87 checked87
  have h89 := replayFast_sound hs S.domain.area_vars hc h88 checked88
  have h90 := replayFast_sound hs S.domain.area_vars hc h89 checked89
  have h91 := replayFast_sound hs S.domain.area_vars hc h90 checked90
  have h92 := replayFast_sound hs S.domain.area_vars hc h91 checked91
  have h93 := replayFast_sound hs S.domain.area_vars hc h92 checked92
  have h94 := replayFast_sound hs S.domain.area_vars hc h93 checked93
  have h95 := replayFast_sound hs S.domain.area_vars hc h94 checked94
  have h96 := replayFast_sound hs S.domain.area_vars hc h95 checked95
  have h97 := replayFast_sound hs S.domain.area_vars hc h96 checked96
  have h98 := replayFast_sound hs S.domain.area_vars hc h97 checked97
  have h99 := replayFast_sound hs S.domain.area_vars hc h98 checked98
  have h100 := replayFast_sound hs S.domain.area_vars hc h99 checked99
  have h101 := replayFast_sound hs S.domain.area_vars hc h100 checked100
  have h102 := replayFast_sound hs S.domain.area_vars hc h101 checked101
  have h103 := replayFast_sound hs S.domain.area_vars hc h102 checked102
  exact h103

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (3,7,8),false,(97660481091/500000000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound262 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,1,7),true,(148397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound269 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,4,8),true,(105607/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (2,3,6),false,(356867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound764 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (1,2,5),true,(75791/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2305 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (4,7,9),true,(49929/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2373 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (4,5,6),true,(135467/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2390 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,2,3),true,(69583/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2401 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (1,4,5),true,(321467/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2408 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (2,3,8),true,(24143/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2443 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (2,7,8),true,(55269/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2444 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,3,4),true,(11371/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2451 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (3,4,6),true,(6081/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2456 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,1,8),true,(349179/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2460 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,7,8),true,(229361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2463 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (3,4,7),true,(91473/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2469 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,2,8),true,(429441/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2470 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,3,7),true,(178123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (1,3,5),true,(279763/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2475 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,3,8),true,(34209/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2479 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (3,4,5),true,(69513/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2482 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (2,6,7),true,(9937/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2484 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (4,6,7),true,(143897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2487 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context45.given) :
    (⟨areaIndex (0,4,7),true,(337839/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Areas
