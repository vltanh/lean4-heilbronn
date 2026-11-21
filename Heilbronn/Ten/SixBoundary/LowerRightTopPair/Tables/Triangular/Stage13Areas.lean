module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage12Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage13Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 13 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage13Areas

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
local notation "facts" => Context7.facts

theorem previous12 (hg : AllHold (SFact.Holds W) Context7.given) :
    AllHold (SFact.Holds W) Context6.given := by
  have hn : Context6.given.all (Context7.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound30 S ht (previous12 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(331761/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound38 S ht (previous12 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(645297607519/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (645297607519/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound46 S ht (previous12 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(39657/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound64 S ht (previous12 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(147529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound70 S ht (previous12 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound72 S ht (previous12 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound74 S ht (previous12 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(148201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound82 S ht (previous12 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(147529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound96 S ht (previous12 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound104 S ht (previous12 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound110 S ht (previous12 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(9587/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound178 S ht (previous12 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound185 S ht (previous12 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound194 S ht (previous12 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(331657/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound197 S ht (previous12 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound205 S ht (previous12 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93593/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound214 S ht (previous12 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(6543/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage12Areas.bound218 S ht (previous12 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(6543/62500)⟩,
    ⟨areaIndex (5,7,9),true,(93593/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),false,(331657/500000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(9587/100000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(115201/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(301201/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,7),true,(147529/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(148201/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(115201/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(147529/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(39657/125000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(645297607519/1000000000000)⟩,
    ⟨areaIndex (0,3,8),true,(331761/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,3,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,7,9) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨4,0,3,8,9⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨7,0,4,5,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def terms4 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause4 : Clause := [(terms4.index facts).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms5 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause5 : Clause := [(terms5.index facts).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation6 : Relation := .affine (0,3,6,9)
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,6,7,8)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,6,7,9)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (4,6,8,9)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def terms11 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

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
    clause11]

def steps0 : List Step := [.regular ⟨.polynomial 0,[53,
    13,
    41],⟨areaIndex (0,3,9),true,(28187/100000)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    2,
    42],⟨areaIndex (0,7,9),true,(4542/15625)⟩⟩,
    .regular ⟨.polynomial 2,[56,
    6,
    49,
    17,
    18],⟨areaIndex (0,4,9),true,(104399/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[47,
    8,
    43,
    12,
    51],⟨areaIndex (5,7,8),true,(61543/500000)⟩⟩,
    .support 4 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [59,
    55] ⟨areaIndex (0,2,3),true,(103009/1000000)⟩,
    .support 5 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    21] ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[64,
    28,
    56,
    62,
    46,
    24,
    11],⟨areaIndex (6,7,8),true,(141053/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[64,
    26,
    52,
    63,
    4,
    27,
    15],⟨areaIndex (4,6,9),true,(94457/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,6,9),true,(94457/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(141053/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(103009/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(61543/500000)⟩,
    ⟨areaIndex (0,4,9),true,(104399/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(4542/15625)⟩,
    ⟨areaIndex (0,3,9),true,(28187/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[65,
    27,
    53,
    64,
    6,
    25,
    10],⟨areaIndex (6,7,9),true,(29589/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[57,
    16,
    52,
    59,
    8,
    24,
    21],⟨areaIndex (3,6,9),true,(59523/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,4,false⟩,[56,
    14,
    49,
    7,
    69,
    38],⟨areaIndex (1,4,9),false,(677023/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,1,2,true⟩,[39,
    15,
    34,
    38,
    48,
    44],⟨areaIndex (1,2,9),false,(651533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[28,
    16,
    23,
    27,
    26,
    21,
    8],⟨areaIndex (5,7,9),true,(49183/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[19,
    13,
    17,
    5,
    51,
    48,
    47],⟨areaIndex (1,2,9),true,(103757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,3,false⟩,[20,
    14,
    18,
    6,
    46,
    45,
    44],⟨areaIndex (1,3,9),true,(100739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[21,
    15,
    19,
    7,
    44,
    40,
    39],⟨areaIndex (1,7,9),true,(103757/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,7,9),true,(103757/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(100739/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(103757/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(49183/500000)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(59523/500000)⟩,
    ⟨areaIndex (6,7,9),true,(29589/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 6,[69,
    57,
    6],⟨areaIndex (0,3,9),true,(152523/500000)⟩⟩,
    .regular ⟨.polynomial 7,[60,
    59,
    10],⟨areaIndex (0,7,8),true,(327053/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[61,
    59,
    9],⟨areaIndex (0,7,9),true,(76089/250000)⟩⟩,
    .regular ⟨.polynomial 3,[63,
    24,
    1,
    28,
    67],⟨areaIndex (5,7,8),true,(12413/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[78,
    42,
    70,
    76,
    2,
    38,
    25],⟨areaIndex (6,7,8),true,(142201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[78,
    40,
    66,
    77,
    2,
    38,
    8],⟨areaIndex (6,7,9),true,(60357/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[70,
    29,
    65,
    72,
    5,
    37,
    34],⟨areaIndex (3,6,9),true,(122243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[39,
    27,
    34,
    38,
    37,
    32,
    3],⟨areaIndex (5,7,9),true,(12319/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,7,9),true,(12319/125000)⟩,
    ⟨areaIndex (3,6,9),true,(122243/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(60357/500000)⟩,
    ⟨areaIndex (6,7,8),true,(142201/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(12413/100000)⟩,
    ⟨areaIndex (0,7,9),true,(76089/250000)⟩,
    ⟨areaIndex (0,7,8),true,(327053/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(152523/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 6,[77,
    65,
    1],⟨areaIndex (0,3,9),true,(308243/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[68,
    67,
    4],⟨areaIndex (0,7,8),true,(328201/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[69,
    67,
    4],⟨areaIndex (0,7,9),true,(153357/500000)⟩⟩,
    .regular ⟨.polynomial 3,[71,
    32,
    1,
    36,
    75],⟨areaIndex (5,7,8),true,(124253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[86,
    50,
    78,
    84,
    2,
    46,
    33],⟨areaIndex (6,7,8),true,(28467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[86,
    48,
    74,
    85,
    2,
    46,
    5],⟨areaIndex (6,7,9),true,(121039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[78,
    37,
    73,
    80,
    5,
    45,
    42],⟨areaIndex (3,6,9),true,(122683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[47,
    35,
    42,
    46,
    45,
    40,
    3],⟨areaIndex (5,7,9),true,(49287/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,7,9),true,(49287/500000)⟩,
    ⟨areaIndex (3,6,9),true,(122683/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(121039/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(28467/200000)⟩,
    ⟨areaIndex (5,7,8),true,(124253/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(153357/500000)⟩,
    ⟨areaIndex (0,7,8),true,(328201/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(308243/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 6,[85,
    73,
    1],⟨areaIndex (0,3,9),true,(308683/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[76,
    75,
    4],⟨areaIndex (0,7,8),true,(65667/200000)⟩⟩,
    .regular ⟨.polynomial 8,[77,
    75,
    4],⟨areaIndex (0,7,9),true,(307039/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[79,
    40,
    1,
    44,
    83],⟨areaIndex (5,7,8),true,(124267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[94,
    58,
    86,
    92,
    2,
    54,
    41],⟨areaIndex (6,7,8),true,(142351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[94,
    56,
    82,
    93,
    2,
    54,
    5],⟨areaIndex (6,7,9),true,(30271/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[86,
    45,
    81,
    88,
    5,
    53,
    50],⟨areaIndex (3,6,9),true,(15343/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[55,
    43,
    50,
    54,
    53,
    48,
    3],⟨areaIndex (5,7,9),true,(98577/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,7,9),true,(98577/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(15343/125000)⟩,
    ⟨areaIndex (6,7,9),true,(30271/250000)⟩,
    ⟨areaIndex (6,7,8),true,(142351/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(124267/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(307039/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(65667/200000)⟩,
    ⟨areaIndex (0,3,9),true,(308683/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 6,[93,
    81,
    1],⟨areaIndex (0,3,9),true,(38593/125000)⟩⟩,
    .regular ⟨.polynomial 7,[84,
    83,
    4],⟨areaIndex (0,7,8),true,(328351/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[85,
    83,
    4],⟨areaIndex (0,7,9),true,(76771/250000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    47,
    82,
    58,
    53],⟨areaIndex (0,4,9),true,(111407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[102,
    66,
    94,
    100,
    2,
    62,
    49],⟨areaIndex (6,7,8),true,(142353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[102,
    64,
    90,
    101,
    1,
    65,
    53],⟨areaIndex (4,6,9),true,(95353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[103,
    65,
    91,
    102,
    3,
    63,
    6],⟨areaIndex (6,7,9),true,(12109/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[95,
    54,
    90,
    97,
    6,
    62,
    59],⟨areaIndex (3,6,9),true,(1918/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,6,9),true,(1918/15625)⟩,
    ⟨areaIndex (6,7,9),true,(12109/100000)⟩,
    ⟨areaIndex (4,6,9),true,(95353/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(142353/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(111407/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(76771/250000)⟩,
    ⟨areaIndex (0,7,8),true,(328351/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(38593/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 6,[101,
    89,
    0],⟨areaIndex (0,3,9),true,(19297/62500)⟩⟩,
    .regular ⟨.polynomial 7,[92,
    91,
    4],⟨areaIndex (0,7,8),true,(328353/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[93,
    91,
    3],⟨areaIndex (0,7,9),true,(30709/100000)⟩⟩,
    .regular ⟨.polynomial 10,[55,
    5,
    51],⟨areaIndex (4,6,8),true,(281353/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[3,
    56,
    91,
    67,
    62],⟨areaIndex (0,4,9),true,(111409/1000000)⟩⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [1,
    69] ⟨areaIndex (3,4,6),true,(137963/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[111,
    73,
    99,
    110,
    1,
    74,
    62],⟨areaIndex (4,6,9),true,(47677/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[112,
    74,
    100,
    111,
    4,
    72,
    15],⟨areaIndex (6,7,9),true,(121091/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (6,7,9),true,(121091/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(47677/500000)⟩,
    ⟨areaIndex (3,4,6),true,(137963/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(111409/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(281353/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(30709/100000)⟩,
    ⟨areaIndex (0,7,8),true,(328353/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(19297/62500)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[104,
    63,
    99,
    106,
    7,
    71,
    68],⟨areaIndex (3,6,9),true,(61377/500000)⟩⟩,
    .regular ⟨.polynomial 6,[110,
    98,
    0],⟨areaIndex (0,3,9),true,(154377/500000)⟩⟩,
    .regular ⟨.polynomial 8,[101,
    99,
    2],⟨areaIndex (0,7,9),true,(307091/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[63,
    4,
    59],⟨areaIndex (4,6,8),true,(140677/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,6,8),true,(140677/500000)⟩,
    ⟨areaIndex (0,7,9),true,(307091/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(154377/500000)⟩,
    ⟨areaIndex (3,6,9),true,(61377/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def bounds : List Endpoint := state7

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage13Coordinates.final_holds S ht hg
  have hs := Context7.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed59 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  have h8 := replayFast_sound hs S.domain.area_vars hc h7 checked7
  exact h8

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,3,8),true,(331761/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,2,6),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,4,7),true,(147529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound108 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,6,7),true,(115201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound193 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound202 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound248 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,2,3),true,(103009/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound250 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound281 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound288 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound300 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,2,9),true,(103757/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound301 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,3,9),true,(100739/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound302 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,7,9),true,(103757/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound389 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (6,7,8),true,(142353/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound402 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,7,8),true,(328353/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound407 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (3,4,6),true,(137963/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound408 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (4,6,9),true,(47677/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound417 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,3,9),true,(154377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound419 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,7,9),true,(307091/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound420 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (4,6,8),true,(140677/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage13Areas
