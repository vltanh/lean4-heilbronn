module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 23 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Areas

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

theorem previous22 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(215575614327/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (215575614327/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(660066679/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (660066679/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(145177/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1330 S ht (previous22 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(268538002851/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (268538002851/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(692936823517/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (692936823517/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(54250726073/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (54250726073/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(389363/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1471 S ht (previous22 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(34479/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1480 S ht (previous22 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(378971/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1488 S ht (previous22 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(865789/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (865789/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(232911/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (232911/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(15537/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1237 S ht (previous22 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(161314428807/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (161314428807/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(337601/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1180 S ht (previous22 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(139347003603/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (139347003603/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(82681/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1374 S ht (previous22 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(182199/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1239 S ht (previous22 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(660067695001/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (660067695001/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(47987/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1183 S ht (previous22 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(334723/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1240 S ht (previous22 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(150687/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound474 S ht (previous22 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(55569/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1430 S ht (previous22 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(91967/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound281 S ht (previous22 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(119669/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1077 S ht (previous22 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(158387/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound851 S ht (previous22 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(260463/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (260463/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(147697/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound505 S ht (previous22 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(367070027101/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (367070027101/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(150687/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound476 S ht (previous22 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(52177/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1322 S ht (previous22 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(13801/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1169 S ht (previous22 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(177329/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1484 S ht (previous22 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(74041/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1481 S ht (previous22 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(94429/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1118 S ht (previous22 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(202818087451/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (202818087451/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(69853/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1111 S ht (previous22 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(407438991771/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (407438991771/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(35092305867/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (35092305867/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(292957/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage22Areas.bound1438 S ht (previous22 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage23Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(292957/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(35092305867/125000000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(407438991771/1000000000000)⟩,
    ⟨areaIndex (3,4,8),true,(69853/250000)⟩,
    ⟨areaIndex (3,4,7),false,(202818087451/500000000000)⟩,
    ⟨areaIndex (2,7,8),true,(94429/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(74041/250000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(177329/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(13801/125000)⟩,
    ⟨areaIndex (1,6,9),true,(52177/500000)⟩,
    ⟨areaIndex (1,5,7),true,(150687/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(367070027101/500000000000)⟩,
    ⟨areaIndex (1,4,7),true,(147697/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(260463/500000)⟩,
    ⟨areaIndex (1,4,5),true,(158387/500000)⟩,
    ⟨areaIndex (1,3,9),true,(119669/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(91967/500000)⟩,
    ⟨areaIndex (1,2,9),true,(55569/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(150687/500000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(334723/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(47987/125000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(660067695001/1000000000000)⟩,
    ⟨areaIndex (0,4,8),true,(182199/500000)⟩,
    ⟨areaIndex (0,4,7),true,(82681/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(139347003603/250000000000)⟩,
    ⟨areaIndex (0,3,9),true,(337601/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(161314428807/250000000000)⟩,
    ⟨areaIndex (0,3,8),true,(15537/40000)⟩,
    ⟨areaIndex (0,3,7),false,(232911/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(865789/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(378971/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(34479/100000)⟩,
    ⟨areaIndex (0,2,8),true,(389363/1000000)⟩,
    ⟨areaIndex (0,2,7),false,(54250726073/125000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(692936823517/1000000000000)⟩,
    ⟨areaIndex (0,1,9),false,(268538002851/500000000000)⟩,
    ⟨areaIndex (0,1,9),true,(145177/500000)⟩,
    ⟨areaIndex (0,1,8),false,(660066679/1000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(215575614327/500000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (3,4,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨7,0,1,2,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨8,0,2,4,9⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨8,0,3,4,9⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨8,0,4,7,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨4,2,3,8,9⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def terms15 : SignedPoly := [((-1),[(1,4,8)]),
    ((1),[(0,1,4)]),
    ((-93/125),[])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (1,8,4,0)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(0,1,9),
    (0,3,9)]),
    ((-1023/1000),[(0,1,9)]),
    ((1023/1000),[(0,1,3)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .affine (0,1,6,9)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,2,6,8)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,2,6,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,3,4,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,3,6,8)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,3,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (0,4,6,7)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,4,8,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,6,7,8)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (0,6,7,9)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,2,5,6)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,4,5,6)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,5,6,7)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (2,4,8,9)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .affine (3,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (4,6,8,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (4,7,8,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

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
    clause36,
    clause37]

def steps0 : List Step := [.regular ⟨.polynomial 0,[68,
    67,
    27],⟨areaIndex (0,4,6),false,(7661/31250)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    12,
    3],⟨areaIndex (3,8,9),false,(221439/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[71,
    17,
    60,
    37,
    61],⟨areaIndex (1,2,8),true,(25917/250000)⟩⟩,
    .regular ⟨.polynomial 3,[69,
    18,
    43,
    38,
    62],⟨areaIndex (1,7,8),true,(3203/31250)⟩⟩,
    .regular ⟨.polynomial 4,[71,
    9,
    46,
    31,
    3],⟨areaIndex (1,6,8),true,(29283/200000)⟩⟩,
    .regular ⟨.polynomial 5,[65,
    14,
    45,
    24,
    58],⟨areaIndex (2,7,8),true,(9521/100000)⟩⟩,
    .regular ⟨.polynomial 6,[64,
    8,
    44,
    23,
    51],⟨areaIndex (2,8,9),true,(96587/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[63,
    49,
    61,
    53,
    58],⟨areaIndex (0,4,6),true,(5357/50000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6),true,(5357/50000)⟩,
    ⟨areaIndex (2,8,9),true,(96587/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(9521/100000)⟩,
    ⟨areaIndex (1,6,8),true,(29283/200000)⟩,
    ⟨areaIndex (1,7,8),true,(3203/31250)⟩,
    ⟨areaIndex (1,2,8),true,(25917/250000)⟩,
    ⟨areaIndex (3,8,9),false,(221439/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(7661/31250)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[60,
    10,
    46,
    21,
    53],⟨areaIndex (3,8,9),true,(47047/500000)⟩⟩,
    .regular ⟨.polynomial 9,[59,
    11,
    47,
    20,
    7],⟨areaIndex (0,4,9),true,(180843/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[50,
    12,
    48,
    14,
    55],⟨areaIndex (7,8,9),true,(46699/500000)⟩⟩,
    .regular ⟨.polynomial 11,[44,
    19,
    40,
    24,
    36],⟨areaIndex (3,4,5),true,(143863/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[45,
    21,
    43,
    25,
    26],⟨areaIndex (1,3,8),true,(106231/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[42,
    17,
    39,
    21,
    38],⟨areaIndex (4,5,7),true,(27819/200000)⟩⟩,
    .regular ⟨.polynomial 14,[34,
    16,
    31,
    25,
    26],⟨areaIndex (2,4,9),true,(108077/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[83],⟨areaIndex (1,4,8),true,(19553/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,4,8),true,(19553/62500)⟩,
    ⟨areaIndex (2,4,9),true,(108077/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(27819/200000)⟩,
    ⟨areaIndex (1,3,8),true,(106231/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(143863/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(46699/500000)⟩,
    ⟨areaIndex (0,4,9),true,(180843/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(47047/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [80,
    65] ⟨areaIndex (0,1,3),true,(16519/125000)⟩,
    .support 17 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [53,
    45] ⟨areaIndex (1,2,4),true,(14791/100000)⟩,
    .support 18 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [2,
    30] ⟨areaIndex (1,3,4),true,(188247/1000000)⟩,
    .support 19 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [42,
    47] ⟨areaIndex (1,4,7),true,(14791/100000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    32] ⟨areaIndex (2,3,4),true,(5569/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[89,
    48,
    13,
    88,
    79,
    18,
    38],⟨areaIndex (2,6,8),true,(103407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[90,
    49,
    14,
    89,
    79,
    56,
    7],⟨areaIndex (2,6,9),true,(159897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[91,
    50,
    15,
    90,
    75,
    10,
    36],⟨areaIndex (3,6,8),true,(25557/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,8),true,(25557/125000)⟩,
    ⟨areaIndex (2,6,9),true,(159897/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(103407/500000)⟩,
    ⟨areaIndex (2,3,4),true,(5569/31250)⟩,
    ⟨areaIndex (1,4,7),true,(14791/100000)⟩,
    ⟨areaIndex (1,3,4),true,(188247/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(14791/100000)⟩,
    ⟨areaIndex (0,1,3),true,(16519/125000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[92,
    51,
    16,
    91,
    74,
    54,
    35],⟨areaIndex (3,6,9),true,(38097/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[93,
    52,
    17,
    92,
    65,
    21,
    29],⟨areaIndex (6,7,8),true,(100633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[94,
    53,
    18,
    93,
    65,
    47,
    29],⟨areaIndex (6,7,9),true,(29893/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[90,
    49,
    68,
    94,
    75,
    56,
    33],⟨areaIndex (4,5,6),true,(32937/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[90,
    44,
    72,
    89,
    84,
    7,
    16],⟨areaIndex (3,4,6),true,(90013/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[91,
    45,
    73,
    90,
    76,
    47,
    15],⟨areaIndex (4,6,7),true,(131091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[85,
    40,
    74,
    84,
    99,
    67,
    66],⟨areaIndex (1,2,6),true,(57691/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[86,
    41,
    75,
    85,
    97,
    62,
    54],⟨areaIndex (1,6,7),true,(57691/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,6,7),true,(57691/500000)⟩,
    ⟨areaIndex (1,2,6),true,(57691/500000)⟩,
    ⟨areaIndex (4,6,7),true,(131091/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(90013/500000)⟩,
    ⟨areaIndex (4,5,6),true,(32937/250000)⟩,
    ⟨areaIndex (6,7,9),true,(29893/200000)⟩,
    ⟨areaIndex (6,7,8),true,(100633/500000)⟩,
    ⟨areaIndex (3,6,9),true,(38097/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,0,1,true⟩,[77,
    34,
    70,
    22,
    100,
    97],⟨areaIndex (0,1,9),false,(267407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[78,
    35,
    71,
    23,
    16,
    14,
    20],⟨areaIndex (1,3,9),true,(60719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,4,8,false⟩,[62,
    6,
    58,
    61,
    59,
    41],⟨areaIndex (4,6,8),false,(522131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[47,
    37,
    26,
    46,
    67,
    62,
    30],⟨areaIndex (1,6,9),true,(13149/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[48,
    38,
    27,
    47,
    15,
    53],⟨areaIndex (2,4,9),true,(108277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[49,
    39,
    28,
    48,
    8,
    42],⟨areaIndex (4,6,9),true,(2699/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[3,
    38,
    40,
    0,
    20,
    7,
    35],⟨areaIndex (1,2,9),true,(56817/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[4,
    39,
    41,
    1,
    19,
    7,
    35],⟨areaIndex (1,7,9),true,(1411/12500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,7,9),true,(1411/12500)⟩,
    ⟨areaIndex (1,2,9),true,(56817/500000)⟩,
    ⟨areaIndex (4,6,9),true,(2699/25000)⟩,
    ⟨areaIndex (2,4,9),true,(108277/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(13149/125000)⟩,
    ⟨areaIndex (4,6,8),false,(522131/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(60719/500000)⟩,
    ⟨areaIndex (0,1,9),false,(267407/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 21,[107,
    81,
    4],⟨areaIndex (0,1,9),true,(36399/125000)⟩⟩,
    .regular ⟨.polynomial 22,[102,
    83,
    19],⟨areaIndex (0,2,8),true,(196407/500000)⟩⟩,
    .regular ⟨.polynomial 23,[103,
    83,
    19],⟨areaIndex (0,2,9),true,(345897/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[35,
    97,
    14],⟨areaIndex (0,3,4),true,(190083/500000)⟩⟩,
    .regular ⟨.polynomial 25,[98,
    86,
    20],⟨areaIndex (0,3,8),true,(48807/125000)⟩⟩,
    .regular ⟨.polynomial 26,[99,
    86,
    20],⟨areaIndex (0,3,9),true,(84597/250000)⟩⟩,
    .regular ⟨.polynomial 27,[38,
    89,
    16],⟨areaIndex (0,4,7),true,(331231/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[85,
    37,
    49],⟨areaIndex (0,4,8),true,(366843/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,8),true,(366843/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(331231/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(84597/250000)⟩,
    ⟨areaIndex (0,3,8),true,(48807/125000)⟩,
    ⟨areaIndex (0,3,4),true,(190083/500000)⟩,
    ⟨areaIndex (0,2,9),true,(345897/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(196407/500000)⟩,
    ⟨areaIndex (0,1,9),true,(36399/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[91,
    90,
    22],⟨areaIndex (0,7,8),true,(193633/500000)⟩⟩,
    .regular ⟨.polynomial 30,[92,
    90,
    22],⟨areaIndex (0,7,9),true,(67093/200000)⟩⟩,
    .regular ⟨.polynomial 31,[74,
    19,
    66],⟨areaIndex (1,2,5),true,(150691/500000)⟩⟩,
    .regular ⟨.polynomial 32,[75,
    78,
    23],⟨areaIndex (1,4,5),true,(79437/250000)⟩⟩,
    .regular ⟨.polynomial 33,[76,
    20,
    53],⟨areaIndex (1,5,7),true,(150691/500000)⟩⟩,
    .regular ⟨.polynomial 34,[46,
    16,
    55],⟨areaIndex (2,4,8),true,(37233/125000)⟩⟩,
    .regular ⟨.polynomial 35,[45,
    65,
    56],⟨areaIndex (3,4,8),true,(140047/500000)⟩⟩,
    .regular ⟨.polynomial 36,[57,
    17,
    55],⟨areaIndex (4,6,8),true,(7349/25000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8),true,(7349/25000)⟩,
    ⟨areaIndex (3,4,8),true,(140047/500000)⟩,
    ⟨areaIndex (2,4,8),true,(37233/125000)⟩,
    ⟨areaIndex (1,5,7),true,(150691/500000)⟩,
    ⟨areaIndex (1,4,5),true,(79437/250000)⟩,
    ⟨areaIndex (1,2,5),true,(150691/500000)⟩,
    ⟨areaIndex (0,7,9),true,(67093/200000)⟩,
    ⟨areaIndex (0,7,8),true,(193633/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 37,[58,
    59,
    45],⟨areaIndex (4,7,8),true,(139699/500000)⟩⟩,
    .regular ⟨.polynomial 2,[126,
    51,
    15,
    92,
    116],⟨areaIndex (1,2,8),true,(4183/40000)⟩⟩,
    .regular ⟨.polynomial 3,[124,
    52,
    9,
    93,
    117],⟨areaIndex (1,7,8),true,(51693/500000)⟩⟩,
    .regular ⟨.polynomial 4,[126,
    3,
    101,
    86,
    58],⟨areaIndex (1,6,8),true,(29359/200000)⟩⟩,
    .regular ⟨.polynomial 5,[120,
    69,
    11,
    79,
    113],⟨areaIndex (2,7,8),true,(95883/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[19,
    63,
    99,
    7,
    106],⟨areaIndex (2,8,9),true,(3041/31250)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    104,
    116,
    14,
    113],⟨areaIndex (0,4,6),true,(21533/200000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    65,
    101,
    8,
    108],⟨areaIndex (3,8,9),true,(23619/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,8,9),true,(23619/250000)⟩,
    ⟨areaIndex (0,4,6),true,(21533/200000)⟩,
    ⟨areaIndex (2,8,9),true,(3041/31250)⟩,
    ⟨areaIndex (2,7,8),true,(95883/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(29359/200000)⟩,
    ⟨areaIndex (1,7,8),true,(51693/500000)⟩,
    ⟨areaIndex (1,2,8),true,(4183/40000)⟩,
    ⟨areaIndex (4,7,8),true,(139699/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 9,[18,
    66,
    102,
    75,
    62],⟨areaIndex (0,4,9),true,(90587/500000)⟩⟩,
    .regular ⟨.polynomial 10,[16,
    67,
    103,
    8,
    110],⟨areaIndex (7,8,9),true,(93929/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[47,
    74,
    14,
    11,
    91],⟨areaIndex (3,4,5),true,(36269/250000)⟩⟩,
    .regular ⟨.polynomial 12,[48,
    76,
    98,
    12,
    81],⟨areaIndex (1,3,8),true,(6711/62500)⟩⟩,
    .regular ⟨.polynomial 13,[16,
    11,
    48,
    76,
    93],⟨areaIndex (4,5,7),true,(27933/200000)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    71,
    15,
    80,
    81],⟨areaIndex (2,4,9),true,(21733/200000)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [29,
    119] ⟨areaIndex (0,1,3),true,(66267/500000)⟩,
    .support 17 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [20,
    99] ⟨areaIndex (1,2,4),true,(73957/500000)⟩]
def state8 : List Endpoint := [⟨areaIndex (1,2,4),true,(73957/500000)⟩,
    ⟨areaIndex (0,1,3),true,(66267/500000)⟩,
    ⟨areaIndex (2,4,9),true,(21733/200000)⟩,
    ⟨areaIndex (4,5,7),true,(27933/200000)⟩,
    ⟨areaIndex (1,3,8),true,(6711/62500)⟩,
    ⟨areaIndex (3,4,5),true,(36269/250000)⟩,
    ⟨areaIndex (7,8,9),true,(93929/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(90587/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.support 19 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [19,
    100] ⟨areaIndex (1,4,7),true,(73957/500000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [19,
    85] ⟨areaIndex (2,3,4),true,(179231/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[142,
    101,
    11,
    141,
    32,
    16,
    20],⟨areaIndex (2,6,8),true,(208441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[143,
    102,
    12,
    142,
    32,
    36,
    5],⟨areaIndex (2,6,9),true,(161077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[144,
    103,
    13,
    143,
    31,
    8,
    21],⟨areaIndex (3,6,8),true,(51423/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[145,
    104,
    14,
    144,
    31,
    43,
    88],⟨areaIndex (3,6,9),true,(153031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[146,
    105,
    15,
    145,
    29,
    19,
    21],⟨areaIndex (6,7,8),true,(40517/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[147,
    106,
    16,
    146,
    29,
    39,
    82],⟨areaIndex (6,7,9),true,(18783/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (6,7,9),true,(18783/125000)⟩,
    ⟨areaIndex (6,7,8),true,(40517/200000)⟩,
    ⟨areaIndex (3,6,9),true,(153031/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(51423/250000)⟩,
    ⟨areaIndex (2,6,9),true,(161077/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(208441/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(179231/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(73957/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[47,
    44,
    121,
    147,
    128,
    28,
    86],⟨areaIndex (4,5,6),true,(132081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[143,
    97,
    125,
    142,
    37,
    7,
    14],⟨areaIndex (3,4,6),true,(181211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[144,
    98,
    126,
    143,
    35,
    100,
    13],⟨areaIndex (4,6,7),true,(32809/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[138,
    93,
    127,
    137,
    152,
    120,
    32],⟨areaIndex (1,2,6),true,(115383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[139,
    94,
    128,
    138,
    150,
    115,
    31],⟨areaIndex (1,6,7),true,(115383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[130,
    87,
    123,
    20,
    14,
    66,
    17],⟨areaIndex (1,3,9),true,(61157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[98,
    88,
    22,
    97,
    118,
    113,
    26],⟨areaIndex (1,6,9),true,(52639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[99,
    89,
    23,
    98,
    13,
    33],⟨areaIndex (2,4,9),true,(108899/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,9),true,(108899/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(52639/500000)⟩,
    ⟨areaIndex (1,3,9),true,(61157/500000)⟩,
    ⟨areaIndex (1,6,7),true,(115383/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115383/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(32809/250000)⟩,
    ⟨areaIndex (3,4,6),true,(181211/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132081/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[100,
    90,
    24,
    99,
    6,
    32],⟨areaIndex (4,6,9),true,(5423/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[54,
    89,
    91,
    0,
    17,
    5,
    31],⟨areaIndex (1,2,9),true,(114219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[55,
    90,
    92,
    1,
    17,
    5,
    31],⟨areaIndex (1,7,9),true,(56727/500000)⟩⟩,
    .regular ⟨.polynomial 21,[158,
    132,
    4],⟨areaIndex (0,1,9),true,(145639/500000)⟩⟩,
    .regular ⟨.polynomial 22,[153,
    134,
    17],⟨areaIndex (0,2,8),true,(394441/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[154,
    134,
    17],⟨areaIndex (0,2,9),true,(347077/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[31,
    148,
    12],⟨areaIndex (0,3,4),true,(95469/250000)⟩⟩,
    .regular ⟨.polynomial 25,[149,
    137,
    18],⟨areaIndex (0,3,8),true,(97923/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,8),true,(97923/250000)⟩,
    ⟨areaIndex (0,3,4),true,(95469/250000)⟩,
    ⟨areaIndex (0,2,9),true,(347077/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(394441/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(145639/500000)⟩,
    ⟨areaIndex (1,7,9),true,(56727/500000)⟩,
    ⟨areaIndex (1,2,9),true,(114219/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(5423/50000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 26,[150,
    137,
    18],⟨areaIndex (0,3,9),true,(339031/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[34,
    140,
    14],⟨areaIndex (0,4,7),true,(331901/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[136,
    33,
    100],⟨areaIndex (0,4,8),true,(183587/500000)⟩⟩,
    .regular ⟨.polynomial 29,[142,
    141,
    20],⟨areaIndex (0,7,8),true,(77717/200000)⟩⟩,
    .regular ⟨.polynomial 30,[143,
    141,
    20],⟨areaIndex (0,7,9),true,(42033/125000)⟩⟩,
    .regular ⟨.polynomial 31,[125,
    17,
    117],⟨areaIndex (1,2,5),true,(301383/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[126,
    129,
    21],⟨areaIndex (1,4,5),true,(318081/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[127,
    18,
    104],⟨areaIndex (1,5,7),true,(301383/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,5,7),true,(301383/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(318081/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301383/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(42033/125000)⟩,
    ⟨areaIndex (0,7,8),true,(77717/200000)⟩,
    ⟨areaIndex (0,4,8),true,(183587/500000)⟩,
    ⟨areaIndex (0,4,7),true,(331901/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(339031/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 34,[42,
    16,
    106],⟨areaIndex (2,4,8),true,(299211/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    116,
    107],⟨areaIndex (3,4,8),true,(70119/250000)⟩⟩,
    .regular ⟨.polynomial 36,[108,
    17,
    106],⟨areaIndex (4,6,8),true,(14723/50000)⟩⟩,
    .regular ⟨.polynomial 37,[109,
    110,
    41],⟨areaIndex (4,7,8),true,(279929/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[177,
    47,
    15,
    143,
    167],⟨areaIndex (1,2,8),true,(26267/250000)⟩⟩,
    .regular ⟨.polynomial 3,[175,
    48,
    9,
    144,
    168],⟨areaIndex (1,7,8),true,(103813/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[177,
    3,
    152,
    137,
    109],⟨areaIndex (1,6,8),true,(29397/200000)⟩⟩,
    .regular ⟨.polynomial 5,[171,
    120,
    11,
    130,
    164],⟨areaIndex (2,7,8),true,(96147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,7,8),true,(96147/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(29397/200000)⟩,
    ⟨areaIndex (1,7,8),true,(103813/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(26267/250000)⟩,
    ⟨areaIndex (4,7,8),true,(279929/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(14723/50000)⟩,
    ⟨areaIndex (3,4,8),true,(70119/250000)⟩,
    ⟨areaIndex (2,4,8),true,(299211/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 6,[19,
    114,
    150,
    7,
    157],⟨areaIndex (2,8,9),true,(97731/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    155,
    167,
    14,
    164],⟨areaIndex (0,4,6),true,(107959/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    116,
    152,
    8,
    159],⟨areaIndex (3,8,9),true,(5919/62500)⟩⟩,
    .regular ⟨.polynomial 9,[18,
    117,
    153,
    126,
    113],⟨areaIndex (0,4,9),true,(45361/250000)⟩⟩,
    .regular ⟨.polynomial 10,[16,
    118,
    154,
    8,
    161],⟨areaIndex (7,8,9),true,(9419/100000)⟩⟩,
    .regular ⟨.polynomial 11,[98,
    125,
    14,
    11,
    142],⟨areaIndex (3,4,5),true,(18171/125000)⟩⟩,
    .regular ⟨.polynomial 12,[99,
    127,
    149,
    12,
    132],⟨areaIndex (1,3,8),true,(107463/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[16,
    11,
    46,
    127,
    144],⟨areaIndex (4,5,7),true,(70011/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,5,7),true,(70011/500000)⟩,
    ⟨areaIndex (1,3,8),true,(107463/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(18171/125000)⟩,
    ⟨areaIndex (7,8,9),true,(9419/100000)⟩,
    ⟨areaIndex (0,4,9),true,(45361/250000)⟩,
    ⟨areaIndex (3,8,9),true,(5919/62500)⟩,
    ⟨areaIndex (0,4,6),true,(107959/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(97731/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 14,[46,
    122,
    15,
    131,
    132],⟨areaIndex (2,4,9),true,(54603/500000)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [29,
    170] ⟨areaIndex (0,1,3),true,(132573/1000000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    134] ⟨areaIndex (2,3,4),true,(180041/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[191,
    150,
    9,
    190,
    30,
    14,
    18],⟨areaIndex (2,6,8),true,(209363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[192,
    151,
    10,
    191,
    30,
    34,
    3],⟨areaIndex (2,6,9),true,(16177/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[193,
    152,
    11,
    192,
    29,
    6,
    19],⟨areaIndex (3,6,8),true,(20609/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[194,
    153,
    12,
    193,
    29,
    40,
    137],⟨areaIndex (3,6,9),true,(153409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[195,
    154,
    13,
    194,
    27,
    17,
    19],⟨areaIndex (6,7,8),true,(203227/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,7,8),true,(203227/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(153409/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(20609/100000)⟩,
    ⟨areaIndex (2,6,9),true,(16177/100000)⟩,
    ⟨areaIndex (2,6,8),true,(209363/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(180041/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(132573/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(54603/500000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[196,
    155,
    14,
    195,
    27,
    37,
    131],⟨areaIndex (6,7,9),true,(75297/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[96,
    42,
    170,
    196,
    177,
    26,
    135],⟨areaIndex (4,5,6),true,(132139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[192,
    146,
    174,
    191,
    35,
    7,
    12],⟨areaIndex (3,4,6),true,(181763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[193,
    147,
    175,
    192,
    33,
    149,
    11],⟨areaIndex (4,6,7),true,(65687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[177,
    134,
    170,
    16,
    10,
    113,
    13],⟨areaIndex (1,3,9),true,(61191/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[145,
    135,
    18,
    144,
    165,
    160,
    22],⟨areaIndex (1,6,9),true,(52661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[146,
    136,
    19,
    145,
    11,
    29],⟨areaIndex (2,4,9),true,(109391/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[147,
    137,
    20,
    146,
    4,
    28],⟨areaIndex (4,6,9),true,(1087/10000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,6,9),true,(1087/10000)⟩,
    ⟨areaIndex (2,4,9),true,(109391/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(52661/500000)⟩,
    ⟨areaIndex (1,3,9),true,(61191/500000)⟩,
    ⟨areaIndex (4,6,7),true,(65687/500000)⟩,
    ⟨areaIndex (3,4,6),true,(181763/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132139/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(75297/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[101,
    136,
    138,
    0,
    64,
    52,
    27],⟨areaIndex (1,2,9),true,(14317/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[102,
    137,
    139,
    1,
    64,
    52,
    27],⟨areaIndex (1,7,9),true,(1777/15625)⟩⟩,
    .regular ⟨.polynomial 21,[205,
    179,
    4],⟨areaIndex (0,1,9),true,(145661/500000)⟩⟩,
    .regular ⟨.polynomial 22,[200,
    181,
    15],⟨areaIndex (0,2,8),true,(395363/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[201,
    181,
    15],⟨areaIndex (0,2,9),true,(34777/100000)⟩⟩,
    .regular ⟨.polynomial 24,[27,
    195,
    10],⟨areaIndex (0,3,4),true,(191361/500000)⟩⟩,
    .regular ⟨.polynomial 25,[196,
    184,
    16],⟨areaIndex (0,3,8),true,(39209/100000)⟩⟩,
    .regular ⟨.polynomial 26,[197,
    184,
    16],⟨areaIndex (0,3,9),true,(339409/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,9),true,(339409/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(39209/100000)⟩,
    ⟨areaIndex (0,3,4),true,(191361/500000)⟩,
    ⟨areaIndex (0,2,9),true,(34777/100000)⟩,
    ⟨areaIndex (0,2,8),true,(395363/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(145661/500000)⟩,
    ⟨areaIndex (1,7,9),true,(1777/15625)⟩,
    ⟨areaIndex (1,2,9),true,(14317/125000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 27,[30,
    187,
    12],⟨areaIndex (0,4,7),true,(332333/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[183,
    29,
    147],⟨areaIndex (0,4,8),true,(91861/250000)⟩⟩,
    .regular ⟨.polynomial 29,[189,
    188,
    18],⟨areaIndex (0,7,8),true,(389227/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[190,
    188,
    18],⟨areaIndex (0,7,9),true,(168297/500000)⟩⟩,
    .regular ⟨.polynomial 32,[172,
    175,
    18],⟨areaIndex (1,4,5),true,(318139/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    14,
    151],⟨areaIndex (2,4,8),true,(150061/500000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    161,
    152],⟨areaIndex (3,4,8),true,(4386/15625)⟩⟩,
    .regular ⟨.polynomial 36,[153,
    15,
    151],⟨areaIndex (4,6,8),true,(2947/10000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,8),true,(2947/10000)⟩,
    ⟨areaIndex (3,4,8),true,(4386/15625)⟩,
    ⟨areaIndex (2,4,8),true,(150061/500000)⟩,
    ⟨areaIndex (1,4,5),true,(318139/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(168297/500000)⟩,
    ⟨areaIndex (0,7,8),true,(389227/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(91861/250000)⟩,
    ⟨areaIndex (0,4,7),true,(332333/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 37,[154,
    155,
    35],⟨areaIndex (4,7,8),true,(28019/100000)⟩⟩,
    .regular ⟨.polynomial 2,[222,
    41,
    13,
    188,
    212],⟨areaIndex (1,2,8),true,(52661/500000)⟩⟩,
    .regular ⟨.polynomial 3,[220,
    42,
    7,
    189,
    213],⟨areaIndex (1,7,8),true,(104007/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[222,
    3,
    197,
    182,
    154],⟨areaIndex (1,6,8),true,(36769/250000)⟩⟩,
    .regular ⟨.polynomial 5,[216,
    165,
    9,
    175,
    209],⟨areaIndex (2,7,8),true,(3851/40000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    159,
    195,
    7,
    202],⟨areaIndex (2,8,9),true,(9799/100000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    200,
    212,
    12,
    209],⟨areaIndex (0,4,6),true,(2703/25000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    161,
    197,
    8,
    204],⟨areaIndex (3,8,9),true,(94793/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,8,9),true,(94793/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(2703/25000)⟩,
    ⟨areaIndex (2,8,9),true,(9799/100000)⟩,
    ⟨areaIndex (2,7,8),true,(3851/40000)⟩,
    ⟨areaIndex (1,6,8),true,(36769/250000)⟩,
    ⟨areaIndex (1,7,8),true,(104007/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(52661/500000)⟩,
    ⟨areaIndex (4,7,8),true,(28019/100000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 9,[16,
    162,
    198,
    171,
    158],⟨areaIndex (0,4,9),true,(181603/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    163,
    199,
    8,
    206],⟨areaIndex (7,8,9),true,(94317/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[143,
    170,
    13,
    11,
    187],⟨areaIndex (3,4,5),true,(145489/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[144,
    172,
    194,
    12,
    177],⟨areaIndex (1,3,8),true,(26879/250000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    11,
    91,
    172,
    189],⟨areaIndex (4,5,7),true,(140157/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[42,
    167,
    15,
    176,
    177],⟨areaIndex (2,4,9),true,(109599/1000000)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    215] ⟨areaIndex (0,1,3),true,(132593/1000000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    179] ⟨areaIndex (2,3,4),true,(180589/1000000)⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,4),true,(180589/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(132593/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(109599/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(140157/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(26879/250000)⟩,
    ⟨areaIndex (3,4,5),true,(145489/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(94317/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(181603/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[236,
    195,
    9,
    235,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(104951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[237,
    196,
    10,
    236,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(16221/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[238,
    197,
    11,
    237,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(41251/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[239,
    198,
    12,
    238,
    27,
    38,
    182],⟨areaIndex (3,6,9),true,(76759/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[240,
    199,
    13,
    239,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(50883/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[241,
    200,
    14,
    240,
    25,
    35,
    176],⟨areaIndex (6,7,9),true,(150741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[141,
    40,
    215,
    241,
    222,
    25,
    180],⟨areaIndex (4,5,6),true,(132149/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[237,
    191,
    219,
    236,
    33,
    7,
    12],⟨areaIndex (3,4,6),true,(182039/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,6),true,(182039/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132149/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(150741/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(50883/250000)⟩,
    ⟨areaIndex (3,6,9),true,(76759/500000)⟩,
    ⟨areaIndex (3,6,8),true,(41251/200000)⟩,
    ⟨areaIndex (2,6,9),true,(16221/100000)⟩,
    ⟨areaIndex (2,6,8),true,(104951/500000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[238,
    192,
    220,
    237,
    31,
    194,
    11],⟨areaIndex (4,6,7),true,(2629/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[222,
    179,
    215,
    16,
    10,
    158,
    13],⟨areaIndex (1,3,9),true,(122423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[190,
    180,
    18,
    189,
    210,
    205,
    22],⟨areaIndex (1,6,9),true,(105343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[191,
    181,
    19,
    190,
    11,
    29],⟨areaIndex (2,4,9),true,(27431/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[192,
    182,
    20,
    191,
    4,
    28],⟨areaIndex (4,6,9),true,(54409/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[146,
    181,
    183,
    0,
    109,
    97,
    27],⟨areaIndex (1,2,9),true,(1147/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[147,
    182,
    184,
    1,
    109,
    97,
    27],⟨areaIndex (1,7,9),true,(113853/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[250,
    224,
    4],⟨areaIndex (0,1,9),true,(291343/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,1,9),true,(291343/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(113853/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(1147/10000)⟩,
    ⟨areaIndex (4,6,9),true,(54409/500000)⟩,
    ⟨areaIndex (2,4,9),true,(27431/250000)⟩,
    ⟨areaIndex (1,6,9),true,(105343/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(122423/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(2629/20000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 22,[245,
    226,
    15],⟨areaIndex (0,2,8),true,(197951/500000)⟩⟩,
    .regular ⟨.polynomial 23,[246,
    226,
    15],⟨areaIndex (0,2,9),true,(34821/100000)⟩⟩,
    .regular ⟨.polynomial 24,[27,
    240,
    10],⟨areaIndex (0,3,4),true,(383159/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[241,
    229,
    16],⟨areaIndex (0,3,8),true,(78451/200000)⟩⟩,
    .regular ⟨.polynomial 26,[242,
    229,
    16],⟨areaIndex (0,3,9),true,(169759/500000)⟩⟩,
    .regular ⟨.polynomial 27,[30,
    232,
    12],⟨areaIndex (0,4,7),true,(33257/100000)⟩⟩,
    .regular ⟨.polynomial 28,[228,
    29,
    192],⟨areaIndex (0,4,8),true,(367603/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[234,
    233,
    18],⟨areaIndex (0,7,8),true,(97383/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,7,8),true,(97383/250000)⟩,
    ⟨areaIndex (0,4,8),true,(367603/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(33257/100000)⟩,
    ⟨areaIndex (0,3,9),true,(169759/500000)⟩,
    ⟨areaIndex (0,3,8),true,(78451/200000)⟩,
    ⟨areaIndex (0,3,4),true,(383159/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(34821/100000)⟩,
    ⟨areaIndex (0,2,8),true,(197951/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 30,[235,
    233,
    18],⟨areaIndex (0,7,9),true,(336741/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[217,
    220,
    18],⟨areaIndex (1,4,5),true,(318149/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    14,
    196],⟨areaIndex (2,4,8),true,(150357/500000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    206,
    197],⟨areaIndex (3,4,8),true,(280793/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[198,
    15,
    196],⟨areaIndex (4,6,8),true,(147409/500000)⟩⟩,
    .regular ⟨.polynomial 37,[199,
    200,
    35],⟨areaIndex (4,7,8),true,(280317/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[267,
    41,
    13,
    233,
    257],⟨areaIndex (1,2,8),true,(21093/200000)⟩⟩,
    .regular ⟨.polynomial 3,[265,
    42,
    7,
    234,
    258],⟨areaIndex (1,7,8),true,(1041/10000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,7,8),true,(1041/10000)⟩,
    ⟨areaIndex (1,2,8),true,(21093/200000)⟩,
    ⟨areaIndex (4,7,8),true,(280317/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(147409/500000)⟩,
    ⟨areaIndex (3,4,8),true,(280793/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150357/500000)⟩,
    ⟨areaIndex (1,4,5),true,(318149/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(336741/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 4,[267,
    3,
    242,
    227,
    199],⟨areaIndex (1,6,8),true,(147121/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[261,
    210,
    9,
    220,
    254],⟨areaIndex (2,7,8),true,(6021/62500)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    204,
    240,
    7,
    247],⟨areaIndex (2,8,9),true,(98149/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    245,
    257,
    12,
    254],⟨areaIndex (0,4,6),true,(54103/500000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    206,
    242,
    8,
    249],⟨areaIndex (3,8,9),true,(23707/250000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    207,
    243,
    216,
    203],⟨areaIndex (0,4,9),true,(181649/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    208,
    244,
    8,
    251],⟨areaIndex (7,8,9),true,(47189/500000)⟩⟩,
    .regular ⟨.polynomial 11,[188,
    215,
    13,
    11,
    232],⟨areaIndex (3,4,5),true,(36383/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,5),true,(36383/250000)⟩,
    ⟨areaIndex (7,8,9),true,(47189/500000)⟩,
    ⟨areaIndex (0,4,9),true,(181649/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(23707/250000)⟩,
    ⟨areaIndex (0,4,6),true,(54103/500000)⟩,
    ⟨areaIndex (2,8,9),true,(98149/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(6021/62500)⟩,
    ⟨areaIndex (1,6,8),true,(147121/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 12,[189,
    217,
    239,
    12,
    222],⟨areaIndex (1,3,8),true,(6721/62500)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    11,
    136,
    217,
    234],⟨areaIndex (4,5,7),true,(17527/125000)⟩⟩,
    .regular ⟨.polynomial 14,[42,
    212,
    15,
    221,
    222],⟨areaIndex (2,4,9),true,(109859/1000000)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    260] ⟨areaIndex (0,1,3),true,(66301/500000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    224] ⟨areaIndex (2,3,4),true,(90473/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[281,
    240,
    9,
    280,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(52557/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[282,
    241,
    10,
    281,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(81243/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[283,
    242,
    11,
    282,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(103161/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,6,8),true,(103161/500000)⟩,
    ⟨areaIndex (2,6,9),true,(81243/500000)⟩,
    ⟨areaIndex (2,6,8),true,(52557/250000)⟩,
    ⟨areaIndex (2,3,4),true,(90473/500000)⟩,
    ⟨areaIndex (0,1,3),true,(66301/500000)⟩,
    ⟨areaIndex (2,4,9),true,(109859/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(17527/125000)⟩,
    ⟨areaIndex (1,3,8),true,(6721/62500)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[284,
    243,
    12,
    283,
    27,
    38,
    227],⟨areaIndex (3,6,9),true,(76779/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[285,
    244,
    13,
    284,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(101839/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[286,
    245,
    14,
    285,
    25,
    35,
    221],⟨areaIndex (6,7,9),true,(18851/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[186,
    40,
    260,
    286,
    267,
    25,
    225],⟨areaIndex (4,5,6),true,(132151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[282,
    236,
    264,
    281,
    33,
    7,
    12],⟨areaIndex (3,4,6),true,(182177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[283,
    237,
    265,
    282,
    31,
    239,
    11],⟨areaIndex (4,6,7),true,(131489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[267,
    224,
    260,
    16,
    10,
    203,
    13],⟨areaIndex (1,3,9),true,(122439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[235,
    225,
    18,
    234,
    255,
    250,
    22],⟨areaIndex (1,6,9),true,(105353/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,6,9),true,(105353/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(122439/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(131489/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(182177/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132151/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(18851/125000)⟩,
    ⟨areaIndex (6,7,8),true,(101839/500000)⟩,
    ⟨areaIndex (3,6,9),true,(76779/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[236,
    226,
    19,
    235,
    11,
    29],⟨areaIndex (2,4,9),true,(109941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[237,
    227,
    20,
    236,
    4,
    28],⟨areaIndex (4,6,9),true,(27219/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[191,
    226,
    228,
    0,
    154,
    142,
    27],⟨areaIndex (1,2,9),true,(14349/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[192,
    227,
    229,
    1,
    154,
    142,
    27],⟨areaIndex (1,7,9),true,(113913/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[295,
    269,
    4],⟨areaIndex (0,1,9),true,(291353/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[290,
    271,
    15],⟨areaIndex (0,2,8),true,(99057/250000)⟩⟩,
    .regular ⟨.polynomial 23,[291,
    271,
    15],⟨areaIndex (0,2,9),true,(174243/500000)⟩⟩,
    .regular ⟨.polynomial 24,[27,
    285,
    10],⟨areaIndex (0,3,4),true,(383383/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,4),true,(383383/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(174243/500000)⟩,
    ⟨areaIndex (0,2,8),true,(99057/250000)⟩,
    ⟨areaIndex (0,1,9),true,(291353/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(113913/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(14349/125000)⟩,
    ⟨areaIndex (4,6,9),true,(27219/250000)⟩,
    ⟨areaIndex (2,4,9),true,(109941/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 25,[286,
    274,
    16],⟨areaIndex (0,3,8),true,(196161/500000)⟩⟩,
    .regular ⟨.polynomial 26,[287,
    274,
    16],⟨areaIndex (0,3,9),true,(169779/500000)⟩⟩,
    .regular ⟨.polynomial 27,[30,
    277,
    12],⟨areaIndex (0,4,7),true,(66539/200000)⟩⟩,
    .regular ⟨.polynomial 28,[273,
    29,
    237],⟨areaIndex (0,4,8),true,(367649/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[279,
    278,
    18],⟨areaIndex (0,7,8),true,(194839/500000)⟩⟩,
    .regular ⟨.polynomial 30,[280,
    278,
    18],⟨areaIndex (0,7,9),true,(42101/125000)⟩⟩,
    .regular ⟨.polynomial 32,[262,
    265,
    18],⟨areaIndex (1,4,5),true,(318151/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    14,
    241],⟨areaIndex (2,4,8),true,(30109/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,8),true,(30109/100000)⟩,
    ⟨areaIndex (1,4,5),true,(318151/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(42101/125000)⟩,
    ⟨areaIndex (0,7,8),true,(194839/500000)⟩,
    ⟨areaIndex (0,4,8),true,(367649/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(66539/200000)⟩,
    ⟨areaIndex (0,3,9),true,(169779/500000)⟩,
    ⟨areaIndex (0,3,8),true,(196161/500000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 35,[35,
    251,
    242],⟨areaIndex (3,4,8),true,(70207/250000)⟩⟩,
    .regular ⟨.polynomial 36,[243,
    15,
    241],⟨areaIndex (4,6,8),true,(73719/250000)⟩⟩,
    .regular ⟨.polynomial 37,[244,
    245,
    35],⟨areaIndex (4,7,8),true,(140189/500000)⟩⟩,
    .regular ⟨.polynomial 2,[312,
    41,
    13,
    278,
    302],⟨areaIndex (1,2,8),true,(26387/250000)⟩⟩,
    .regular ⟨.polynomial 3,[310,
    42,
    7,
    279,
    303],⟨areaIndex (1,7,8),true,(6509/62500)⟩⟩,
    .regular ⟨.polynomial 4,[312,
    3,
    287,
    272,
    244],⟨areaIndex (1,6,8),true,(147143/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[306,
    255,
    9,
    265,
    299],⟨areaIndex (2,7,8),true,(19273/200000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    249,
    285,
    7,
    292],⟨areaIndex (2,8,9),true,(12281/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,8,9),true,(12281/125000)⟩,
    ⟨areaIndex (2,7,8),true,(19273/200000)⟩,
    ⟨areaIndex (1,6,8),true,(147143/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(6509/62500)⟩,
    ⟨areaIndex (1,2,8),true,(26387/250000)⟩,
    ⟨areaIndex (4,7,8),true,(140189/500000)⟩,
    ⟨areaIndex (4,6,8),true,(73719/250000)⟩,
    ⟨areaIndex (3,4,8),true,(70207/250000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 7,[16,
    290,
    302,
    12,
    299],⟨areaIndex (0,4,6),true,(21649/200000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    251,
    287,
    8,
    294],⟨areaIndex (3,8,9),true,(94843/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    252,
    288,
    261,
    248],⟨areaIndex (0,4,9),true,(36333/200000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    253,
    289,
    8,
    296],⟨areaIndex (7,8,9),true,(94407/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[233,
    260,
    13,
    11,
    277],⟨areaIndex (3,4,5),true,(36387/250000)⟩⟩,
    .regular ⟨.polynomial 12,[234,
    262,
    284,
    12,
    267],⟨areaIndex (1,3,8),true,(13443/125000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    11,
    181,
    262,
    279],⟨areaIndex (4,5,7),true,(140243/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[42,
    257,
    15,
    266,
    267],⟨areaIndex (2,4,9),true,(110027/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,9),true,(110027/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(140243/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(13443/125000)⟩,
    ⟨areaIndex (3,4,5),true,(36387/250000)⟩,
    ⟨areaIndex (7,8,9),true,(94407/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(36333/200000)⟩,
    ⟨areaIndex (3,8,9),true,(94843/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21649/200000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    305] ⟨areaIndex (0,1,3),true,(132607/1000000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    269] ⟨areaIndex (2,3,4),true,(45293/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[326,
    285,
    9,
    325,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(105213/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[327,
    286,
    10,
    326,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(162659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[328,
    287,
    11,
    327,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(51587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[329,
    288,
    12,
    328,
    27,
    38,
    272],⟨areaIndex (3,6,9),true,(153573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[330,
    289,
    13,
    329,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(50937/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[331,
    290,
    14,
    330,
    25,
    35,
    266],⟨areaIndex (6,7,9),true,(3771/25000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (6,7,9),true,(3771/25000)⟩,
    ⟨areaIndex (6,7,8),true,(50937/250000)⟩,
    ⟨areaIndex (3,6,9),true,(153573/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(51587/250000)⟩,
    ⟨areaIndex (2,6,9),true,(162659/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(105213/500000)⟩,
    ⟨areaIndex (2,3,4),true,(45293/250000)⟩,
    ⟨areaIndex (0,1,3),true,(132607/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[231,
    40,
    305,
    331,
    312,
    25,
    270],⟨areaIndex (4,5,6),true,(16519/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[327,
    281,
    309,
    326,
    33,
    7,
    12],⟨areaIndex (3,4,6),true,(182249/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[328,
    282,
    310,
    327,
    31,
    284,
    11],⟨areaIndex (4,6,7),true,(13151/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[312,
    269,
    305,
    16,
    10,
    248,
    13],⟨areaIndex (1,3,9),true,(24489/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[280,
    270,
    18,
    279,
    300,
    295,
    22],⟨areaIndex (1,6,9),true,(52679/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[281,
    271,
    19,
    280,
    11,
    29],⟨areaIndex (2,4,9),true,(55039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[282,
    272,
    20,
    281,
    4,
    28],⟨areaIndex (4,6,9),true,(54453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[236,
    271,
    273,
    0,
    199,
    187,
    27],⟨areaIndex (1,2,9),true,(22969/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,2,9),true,(22969/200000)⟩,
    ⟨areaIndex (4,6,9),true,(54453/500000)⟩,
    ⟨areaIndex (2,4,9),true,(55039/500000)⟩,
    ⟨areaIndex (1,6,9),true,(52679/500000)⟩,
    ⟨areaIndex (1,3,9),true,(24489/200000)⟩,
    ⟨areaIndex (4,6,7),true,(13151/100000)⟩,
    ⟨areaIndex (3,4,6),true,(182249/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(16519/125000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[237,
    272,
    274,
    1,
    199,
    187,
    27],⟨areaIndex (1,7,9),true,(113941/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[340,
    314,
    4],⟨areaIndex (0,1,9),true,(145679/500000)⟩⟩,
    .regular ⟨.polynomial 22,[335,
    316,
    15],⟨areaIndex (0,2,8),true,(198213/500000)⟩⟩,
    .regular ⟨.polynomial 23,[336,
    316,
    15],⟨areaIndex (0,2,9),true,(348659/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[27,
    330,
    10],⟨areaIndex (0,3,4),true,(191747/500000)⟩⟩,
    .regular ⟨.polynomial 25,[331,
    319,
    16],⟨areaIndex (0,3,8),true,(98087/250000)⟩⟩,
    .regular ⟨.polynomial 26,[332,
    319,
    16],⟨areaIndex (0,3,9),true,(339573/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[30,
    322,
    12],⟨areaIndex (0,4,7),true,(66551/200000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,7),true,(66551/200000)⟩,
    ⟨areaIndex (0,3,9),true,(339573/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(98087/250000)⟩,
    ⟨areaIndex (0,3,4),true,(191747/500000)⟩,
    ⟨areaIndex (0,2,9),true,(348659/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(198213/500000)⟩,
    ⟨areaIndex (0,1,9),true,(145679/500000)⟩,
    ⟨areaIndex (1,7,9),true,(113941/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 28,[318,
    29,
    282],⟨areaIndex (0,4,8),true,(73533/200000)⟩⟩,
    .regular ⟨.polynomial 29,[324,
    323,
    18],⟨areaIndex (0,7,8),true,(97437/250000)⟩⟩,
    .regular ⟨.polynomial 30,[325,
    323,
    18],⟨areaIndex (0,7,9),true,(8421/25000)⟩⟩,
    .regular ⟨.polynomial 32,[307,
    310,
    18],⟨areaIndex (1,4,5),true,(39769/125000)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    14,
    286],⟨areaIndex (2,4,8),true,(150663/500000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    296,
    287],⟨areaIndex (3,4,8),true,(280843/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[288,
    15,
    286],⟨areaIndex (4,6,8),true,(147453/500000)⟩⟩,
    .regular ⟨.polynomial 37,[289,
    290,
    35],⟨areaIndex (4,7,8),true,(280407/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,7,8),true,(280407/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(147453/500000)⟩,
    ⟨areaIndex (3,4,8),true,(280843/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150663/500000)⟩,
    ⟨areaIndex (1,4,5),true,(39769/125000)⟩,
    ⟨areaIndex (0,7,9),true,(8421/25000)⟩,
    ⟨areaIndex (0,7,8),true,(97437/250000)⟩,
    ⟨areaIndex (0,4,8),true,(73533/200000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 2,[357,
    41,
    13,
    323,
    347],⟨areaIndex (1,2,8),true,(26399/250000)⟩⟩,
    .regular ⟨.polynomial 3,[355,
    42,
    7,
    324,
    348],⟨areaIndex (1,7,8),true,(20833/200000)⟩⟩,
    .regular ⟨.polynomial 5,[350,
    299,
    8,
    309,
    343],⟨areaIndex (2,7,8),true,(96379/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    293,
    329,
    6,
    336],⟨areaIndex (2,8,9),true,(98309/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    334,
    346,
    11,
    343],⟨areaIndex (0,4,6),true,(108263/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[15,
    295,
    331,
    7,
    338],⟨areaIndex (3,8,9),true,(94849/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[15,
    296,
    332,
    305,
    292],⟨areaIndex (0,4,9),true,(22709/125000)⟩⟩,
    .regular ⟨.polynomial 10,[13,
    297,
    333,
    7,
    340],⟨areaIndex (7,8,9),true,(94421/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (7,8,9),true,(94421/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(22709/125000)⟩,
    ⟨areaIndex (3,8,9),true,(94849/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(108263/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(98309/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(96379/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(20833/200000)⟩,
    ⟨areaIndex (1,2,8),true,(26399/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 11,[277,
    304,
    12,
    10,
    321],⟨areaIndex (3,4,5),true,(72777/500000)⟩⟩,
    .regular ⟨.polynomial 12,[278,
    306,
    328,
    11,
    311],⟨areaIndex (1,3,8),true,(26887/250000)⟩⟩,
    .regular ⟨.polynomial 13,[14,
    10,
    225,
    306,
    323],⟨areaIndex (4,5,7),true,(4383/31250)⟩⟩,
    .regular ⟨.polynomial 14,[41,
    301,
    14,
    310,
    311],⟨areaIndex (2,4,9),true,(27533/250000)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [26,
    349] ⟨areaIndex (0,1,3),true,(132609/1000000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [16,
    313] ⟨areaIndex (2,3,4),true,(90657/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[370,
    329,
    9,
    369,
    27,
    13,
    17],⟨areaIndex (2,6,8),true,(210547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[371,
    330,
    10,
    370,
    27,
    31,
    3],⟨areaIndex (2,6,9),true,(81383/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,6,9),true,(81383/500000)⟩,
    ⟨areaIndex (2,6,8),true,(210547/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(90657/500000)⟩,
    ⟨areaIndex (0,1,3),true,(132609/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(27533/250000)⟩,
    ⟨areaIndex (4,5,7),true,(4383/31250)⟩,
    ⟨areaIndex (1,3,8),true,(26887/250000)⟩,
    ⟨areaIndex (3,4,5),true,(72777/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[372,
    331,
    11,
    371,
    26,
    6,
    18],⟨areaIndex (3,6,8),true,(206359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[373,
    332,
    12,
    372,
    26,
    37,
    316],⟨areaIndex (3,6,9),true,(153579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[374,
    333,
    13,
    373,
    24,
    16,
    18],⟨areaIndex (6,7,8),true,(203781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[375,
    334,
    14,
    374,
    24,
    34,
    310],⟨areaIndex (6,7,9),true,(30171/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[370,
    324,
    352,
    369,
    31,
    6,
    11],⟨areaIndex (3,4,6),true,(182287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[371,
    325,
    353,
    370,
    29,
    327,
    10],⟨areaIndex (4,6,7),true,(411/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[355,
    312,
    348,
    15,
    9,
    291,
    12],⟨areaIndex (1,3,9),true,(122449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[323,
    313,
    17,
    322,
    9,
    26],⟨areaIndex (2,4,9),true,(22033/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,4,9),true,(22033/200000)⟩,
    ⟨areaIndex (1,3,9),true,(122449/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(411/3125)⟩,
    ⟨areaIndex (3,4,6),true,(182287/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(30171/200000)⟩,
    ⟨areaIndex (6,7,8),true,(203781/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(153579/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(206359/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[324,
    314,
    18,
    323,
    3,
    25],⟨areaIndex (4,6,9),true,(108921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[278,
    313,
    315,
    0,
    241,
    229,
    24],⟨areaIndex (1,2,9),true,(28719/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[279,
    314,
    316,
    1,
    241,
    229,
    24],⟨areaIndex (1,7,9),true,(22791/200000)⟩⟩,
    .regular ⟨.polynomial 22,[376,
    357,
    12],⟨areaIndex (0,2,8),true,(396547/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[377,
    357,
    12],⟨areaIndex (0,2,9),true,(174383/500000)⟩⟩,
    .regular ⟨.polynomial 24,[24,
    371,
    8],⟨areaIndex (0,3,4),true,(7671/20000)⟩⟩,
    .regular ⟨.polynomial 25,[372,
    360,
    13],⟨areaIndex (0,3,8),true,(392359/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[373,
    360,
    13],⟨areaIndex (0,3,9),true,(339579/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,9),true,(339579/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(392359/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(7671/20000)⟩,
    ⟨areaIndex (0,2,9),true,(174383/500000)⟩,
    ⟨areaIndex (0,2,8),true,(396547/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(22791/200000)⟩,
    ⟨areaIndex (1,2,9),true,(28719/250000)⟩,
    ⟨areaIndex (4,6,9),true,(108921/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 27,[27,
    363,
    10],⟨areaIndex (0,4,7),true,(332783/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[359,
    26,
    323],⟨areaIndex (0,4,8),true,(45959/125000)⟩⟩,
    .regular ⟨.polynomial 29,[365,
    364,
    15],⟨areaIndex (0,7,8),true,(389781/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[366,
    364,
    15],⟨areaIndex (0,7,9),true,(67371/200000)⟩⟩,
    .regular ⟨.polynomial 34,[32,
    12,
    326],⟨areaIndex (2,4,8),true,(150737/500000)⟩⟩,
    .regular ⟨.polynomial 35,[31,
    336,
    327],⟨areaIndex (3,4,8),true,(280849/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[328,
    13,
    326],⟨areaIndex (4,6,8),true,(294921/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[329,
    330,
    31],⟨areaIndex (4,7,8),true,(280421/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,7,8),true,(280421/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(294921/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(280849/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150737/500000)⟩,
    ⟨areaIndex (0,7,9),true,(67371/200000)⟩,
    ⟨areaIndex (0,7,8),true,(389781/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(45959/125000)⟩,
    ⟨areaIndex (0,4,7),true,(332783/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 2,[397,
    37,
    12,
    363,
    387],⟨areaIndex (1,2,8),true,(169/1600)⟩⟩,
    .regular ⟨.polynomial 3,[395,
    38,
    6,
    364,
    388],⟨areaIndex (1,7,8),true,(4167/40000)⟩⟩,
    .regular ⟨.polynomial 4,[397,
    3,
    372,
    357,
    329],⟨areaIndex (1,6,8),true,(3679/25000)⟩⟩,
    .regular ⟨.polynomial 5,[391,
    340,
    8,
    350,
    384],⟨areaIndex (2,7,8),true,(19277/200000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    334,
    370,
    7,
    377],⟨areaIndex (2,8,9),true,(98347/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    375,
    387,
    11,
    384],⟨areaIndex (0,4,6),true,(6767/62500)⟩⟩,
    .regular ⟨.polynomial 8,[15,
    336,
    372,
    8,
    379],⟨areaIndex (3,8,9),true,(94851/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[15,
    337,
    373,
    346,
    333],⟨areaIndex (0,4,9),true,(90837/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,9),true,(90837/500000)⟩,
    ⟨areaIndex (3,8,9),true,(94851/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(6767/62500)⟩,
    ⟨areaIndex (2,8,9),true,(98347/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(19277/200000)⟩,
    ⟨areaIndex (1,6,8),true,(3679/25000)⟩,
    ⟨areaIndex (1,7,8),true,(4167/40000)⟩,
    ⟨areaIndex (1,2,8),true,(169/1600)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 10,[13,
    338,
    374,
    8,
    381],⟨areaIndex (7,8,9),true,(94427/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[318,
    345,
    53,
    11,
    362],⟨areaIndex (3,4,5),true,(145557/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[319,
    347,
    369,
    12,
    352],⟨areaIndex (1,3,8),true,(107549/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[55,
    11,
    266,
    347,
    364],⟨areaIndex (4,5,7),true,(70131/500000)⟩⟩,
    .regular ⟨.polynomial 14,[38,
    342,
    15,
    351,
    352],⟨areaIndex (2,4,9),true,(55099/500000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [16,
    353] ⟨areaIndex (2,3,4),true,(181403/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[410,
    369,
    8,
    409,
    26,
    13,
    17],⟨areaIndex (2,6,8),true,(105311/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[411,
    370,
    9,
    410,
    26,
    29,
    2],⟨areaIndex (2,6,9),true,(10177/62500)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,6,9),true,(10177/62500)⟩,
    ⟨areaIndex (2,6,8),true,(105311/500000)⟩,
    ⟨areaIndex (2,3,4),true,(181403/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(55099/500000)⟩,
    ⟨areaIndex (4,5,7),true,(70131/500000)⟩,
    ⟨areaIndex (1,3,8),true,(107549/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(145557/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(94427/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[412,
    371,
    10,
    411,
    25,
    5,
    18],⟨areaIndex (3,6,8),true,(51591/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[413,
    372,
    11,
    412,
    25,
    34,
    356],⟨areaIndex (3,6,9),true,(76791/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[414,
    373,
    12,
    413,
    23,
    16,
    18],⟨areaIndex (6,7,8),true,(203797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[415,
    374,
    13,
    414,
    23,
    32,
    350],⟨areaIndex (6,7,9),true,(75431/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[410,
    364,
    392,
    409,
    30,
    6,
    10],⟨areaIndex (3,4,6),true,(182309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[411,
    365,
    393,
    410,
    28,
    367,
    9],⟨areaIndex (4,6,7),true,(32881/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[362,
    352,
    15,
    361,
    382,
    377,
    19],⟨areaIndex (1,6,9),true,(52681/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[363,
    353,
    16,
    362,
    9,
    26],⟨areaIndex (2,4,9),true,(110219/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,9),true,(110219/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(52681/500000)⟩,
    ⟨areaIndex (4,6,7),true,(32881/250000)⟩,
    ⟨areaIndex (3,4,6),true,(182309/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(75431/500000)⟩,
    ⟨areaIndex (6,7,8),true,(203797/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(76791/500000)⟩,
    ⟨areaIndex (3,6,8),true,(51591/250000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[364,
    354,
    17,
    363,
    3,
    25],⟨areaIndex (4,6,9),true,(10893/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[318,
    353,
    355,
    0,
    281,
    269,
    24],⟨areaIndex (1,2,9),true,(22979/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[319,
    354,
    356,
    1,
    281,
    269,
    24],⟨areaIndex (1,7,9),true,(113961/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[422,
    396,
    4],⟨areaIndex (0,1,9),true,(145681/500000)⟩⟩,
    .regular ⟨.polynomial 22,[417,
    398,
    13],⟨areaIndex (0,2,8),true,(198311/500000)⟩⟩,
    .regular ⟨.polynomial 23,[418,
    398,
    13],⟨areaIndex (0,2,9),true,(10901/31250)⟩⟩,
    .regular ⟨.polynomial 24,[24,
    412,
    9],⟨areaIndex (0,3,4),true,(383581/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[413,
    401,
    14],⟨areaIndex (0,3,8),true,(98091/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,8),true,(98091/250000)⟩,
    ⟨areaIndex (0,3,4),true,(383581/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(10901/31250)⟩,
    ⟨areaIndex (0,2,8),true,(198311/500000)⟩,
    ⟨areaIndex (0,1,9),true,(145681/500000)⟩,
    ⟨areaIndex (1,7,9),true,(113961/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(22979/200000)⟩,
    ⟨areaIndex (4,6,9),true,(10893/100000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 26,[414,
    401,
    14],⟨areaIndex (0,3,9),true,(169791/500000)⟩⟩,
    .regular ⟨.polynomial 27,[27,
    404,
    11],⟨areaIndex (0,4,7),true,(83199/250000)⟩⟩,
    .regular ⟨.polynomial 28,[400,
    26,
    364],⟨areaIndex (0,4,8),true,(183837/500000)⟩⟩,
    .regular ⟨.polynomial 29,[406,
    405,
    16],⟨areaIndex (0,7,8),true,(389797/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[407,
    405,
    16],⟨areaIndex (0,7,9),true,(168431/500000)⟩⟩,
    .regular ⟨.polynomial 34,[32,
    13,
    367],⟨areaIndex (2,4,8),true,(150783/500000)⟩⟩,
    .regular ⟨.polynomial 35,[31,
    377,
    368],⟨areaIndex (3,4,8),true,(280851/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[369,
    14,
    367],⟨areaIndex (4,6,8),true,(29493/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,6,8),true,(29493/100000)⟩,
    ⟨areaIndex (3,4,8),true,(280851/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150783/500000)⟩,
    ⟨areaIndex (0,7,9),true,(168431/500000)⟩,
    ⟨areaIndex (0,7,8),true,(389797/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(183837/500000)⟩,
    ⟨areaIndex (0,4,7),true,(83199/250000)⟩,
    ⟨areaIndex (0,3,9),true,(169791/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 37,[370,
    371,
    31],⟨areaIndex (4,7,8),true,(280427/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[438,
    37,
    12,
    404,
    428],⟨areaIndex (1,2,8),true,(52821/500000)⟩⟩,
    .regular ⟨.polynomial 3,[436,
    38,
    6,
    405,
    429],⟨areaIndex (1,7,8),true,(5209/50000)⟩⟩,
    .regular ⟨.polynomial 5,[431,
    380,
    7,
    390,
    424],⟨areaIndex (2,7,8),true,(96389/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    374,
    410,
    6,
    417],⟨areaIndex (2,8,9),true,(9837/100000)⟩⟩,
    .regular ⟨.polynomial 7,[14,
    415,
    427,
    10,
    424],⟨areaIndex (0,4,6),true,(108277/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[14,
    376,
    412,
    7,
    419],⟨areaIndex (3,8,9),true,(23713/250000)⟩⟩,
    .regular ⟨.polynomial 9,[14,
    377,
    413,
    386,
    373],⟨areaIndex (0,4,9),true,(7267/40000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,4,9),true,(7267/40000)⟩,
    ⟨areaIndex (3,8,9),true,(23713/250000)⟩,
    ⟨areaIndex (0,4,6),true,(108277/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(9837/100000)⟩,
    ⟨areaIndex (2,7,8),true,(96389/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(5209/50000)⟩,
    ⟨areaIndex (1,2,8),true,(52821/500000)⟩,
    ⟨areaIndex (4,7,8),true,(280427/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 10,[12,
    378,
    414,
    7,
    421],⟨areaIndex (7,8,9),true,(9443/100000)⟩⟩,
    .regular ⟨.polynomial 11,[358,
    385,
    93,
    10,
    402],⟨areaIndex (3,4,5),true,(72779/500000)⟩⟩,
    .regular ⟨.polynomial 13,[94,
    9,
    305,
    386,
    403],⟨areaIndex (4,5,7),true,(28053/200000)⟩⟩,
    .regular ⟨.polynomial 14,[37,
    381,
    13,
    390,
    391],⟨areaIndex (2,4,9),true,(689/6250)⟩⟩,
    .support 16 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [24,
    429] ⟨areaIndex (0,1,3),true,(132611/1000000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    393] ⟨areaIndex (2,3,4),true,(90729/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[450,
    409,
    8,
    449,
    25,
    12,
    16],⟨areaIndex (2,6,8),true,(210667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[451,
    410,
    9,
    450,
    25,
    29,
    3],⟨areaIndex (2,6,9),true,(162873/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,6,9),true,(162873/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(210667/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(90729/500000)⟩,
    ⟨areaIndex (0,1,3),true,(132611/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(689/6250)⟩,
    ⟨areaIndex (4,5,7),true,(28053/200000)⟩,
    ⟨areaIndex (3,4,5),true,(72779/500000)⟩,
    ⟨areaIndex (7,8,9),true,(9443/100000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[452,
    411,
    10,
    451,
    24,
    45,
    17],⟨areaIndex (3,6,8),true,(41273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[453,
    412,
    11,
    452,
    24,
    74,
    396],⟨areaIndex (3,6,9),true,(153583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[454,
    413,
    12,
    453,
    22,
    15,
    17],⟨areaIndex (6,7,8),true,(50951/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[455,
    414,
    13,
    454,
    22,
    32,
    390],⟨areaIndex (6,7,9),true,(30173/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[450,
    404,
    432,
    449,
    29,
    6,
    10],⟨areaIndex (3,4,6),true,(182321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[451,
    405,
    433,
    450,
    27,
    407,
    10],⟨areaIndex (4,6,7),true,(65763/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[435,
    392,
    428,
    14,
    9,
    371,
    51],⟨areaIndex (1,3,9),true,(2449/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[403,
    393,
    16,
    402,
    9,
    25],⟨areaIndex (2,4,9),true,(27563/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,9),true,(27563/250000)⟩,
    ⟨areaIndex (1,3,9),true,(2449/20000)⟩,
    ⟨areaIndex (4,6,7),true,(65763/500000)⟩,
    ⟨areaIndex (3,4,6),true,(182321/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(30173/200000)⟩,
    ⟨areaIndex (6,7,8),true,(50951/250000)⟩,
    ⟨areaIndex (3,6,9),true,(153583/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(41273/200000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[404,
    394,
    17,
    403,
    3,
    24],⟨areaIndex (4,6,9),true,(54467/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[358,
    393,
    395,
    0,
    321,
    309,
    23],⟨areaIndex (1,2,9),true,(57453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[359,
    394,
    396,
    1,
    321,
    309,
    23],⟨areaIndex (1,7,9),true,(22793/200000)⟩⟩,
    .regular ⟨.polynomial 22,[456,
    437,
    12],⟨areaIndex (0,2,8),true,(396667/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[457,
    437,
    12],⟨areaIndex (0,2,9),true,(348873/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[23,
    451,
    8],⟨areaIndex (0,3,4),true,(191799/500000)⟩⟩,
    .regular ⟨.polynomial 25,[452,
    440,
    13],⟨areaIndex (0,3,8),true,(78473/200000)⟩⟩,
    .regular ⟨.polynomial 26,[453,
    440,
    13],⟨areaIndex (0,3,9),true,(339583/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,9),true,(339583/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(78473/200000)⟩,
    ⟨areaIndex (0,3,4),true,(191799/500000)⟩,
    ⟨areaIndex (0,2,9),true,(348873/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(396667/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(22793/200000)⟩,
    ⟨areaIndex (1,2,9),true,(57453/500000)⟩,
    ⟨areaIndex (4,6,9),true,(54467/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 27,[26,
    443,
    10],⟨areaIndex (0,4,7),true,(332803/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[439,
    25,
    403],⟨areaIndex (0,4,8),true,(14707/40000)⟩⟩,
    .regular ⟨.polynomial 29,[445,
    444,
    15],⟨areaIndex (0,7,8),true,(97451/250000)⟩⟩,
    .regular ⟨.polynomial 30,[446,
    444,
    15],⟨areaIndex (0,7,9),true,(67373/200000)⟩⟩,
    .regular ⟨.polynomial 34,[31,
    12,
    406],⟨areaIndex (2,4,8),true,(150811/500000)⟩⟩,
    .regular ⟨.polynomial 35,[30,
    416,
    407],⟨areaIndex (3,4,8),true,(70213/250000)⟩⟩,
    .regular ⟨.polynomial 36,[408,
    13,
    406],⟨areaIndex (4,6,8),true,(147467/500000)⟩⟩,
    .regular ⟨.polynomial 37,[409,
    410,
    30],⟨areaIndex (4,7,8),true,(28043/100000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (4,7,8),true,(28043/100000)⟩,
    ⟨areaIndex (4,6,8),true,(147467/500000)⟩,
    ⟨areaIndex (3,4,8),true,(70213/250000)⟩,
    ⟨areaIndex (2,4,8),true,(150811/500000)⟩,
    ⟨areaIndex (0,7,9),true,(67373/200000)⟩,
    ⟨areaIndex (0,7,8),true,(97451/250000)⟩,
    ⟨areaIndex (0,4,8),true,(14707/40000)⟩,
    ⟨areaIndex (0,4,7),true,(332803/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 2,[477,
    36,
    12,
    443,
    467],⟨areaIndex (1,2,8),true,(105653/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[475,
    37,
    6,
    444,
    468],⟨areaIndex (1,7,8),true,(52091/500000)⟩⟩,
    .regular ⟨.polynomial 4,[477,
    3,
    452,
    437,
    409],⟨areaIndex (1,6,8),true,(29433/200000)⟩⟩,
    .regular ⟨.polynomial 5,[471,
    420,
    8,
    430,
    464],⟨areaIndex (2,7,8),true,(9639/100000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    414,
    450,
    7,
    457],⟨areaIndex (2,8,9),true,(19677/200000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    455,
    467,
    11,
    464],⟨areaIndex (0,4,6),true,(108279/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[14,
    416,
    452,
    425,
    412],⟨areaIndex (0,4,9),true,(45419/250000)⟩⟩,
    .regular ⟨.polynomial 10,[12,
    417,
    453,
    7,
    460],⟨areaIndex (7,8,9),true,(2951/31250)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (7,8,9),true,(2951/31250)⟩,
    ⟨areaIndex (0,4,9),true,(45419/250000)⟩,
    ⟨areaIndex (0,4,6),true,(108279/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(19677/200000)⟩,
    ⟨areaIndex (2,7,8),true,(9639/100000)⟩,
    ⟨areaIndex (1,6,8),true,(29433/200000)⟩,
    ⟨areaIndex (1,7,8),true,(52091/500000)⟩,
    ⟨areaIndex (1,2,8),true,(105653/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 12,[397,
    425,
    447,
    10,
    430],⟨areaIndex (1,3,8),true,(2151/20000)⟩⟩,
    .regular ⟨.polynomial 13,[133,
    9,
    344,
    425,
    442],⟨areaIndex (4,5,7),true,(70133/500000)⟩⟩,
    .regular ⟨.polynomial 14,[36,
    420,
    13,
    429,
    430],⟨areaIndex (2,4,9),true,(22053/200000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    431] ⟨areaIndex (2,3,4),true,(45373/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[488,
    447,
    6,
    487,
    24,
    11,
    15],⟨areaIndex (2,6,8),true,(26337/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[489,
    448,
    7,
    488,
    24,
    27,
    2],⟨areaIndex (2,6,9),true,(81449/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[490,
    449,
    8,
    489,
    23,
    5,
    16],⟨areaIndex (3,6,8),true,(103183/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[491,
    450,
    9,
    490,
    23,
    32,
    434],⟨areaIndex (3,6,9),true,(9599/62500)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,6,9),true,(9599/62500)⟩,
    ⟨areaIndex (3,6,8),true,(103183/500000)⟩,
    ⟨areaIndex (2,6,9),true,(81449/500000)⟩,
    ⟨areaIndex (2,6,8),true,(26337/125000)⟩,
    ⟨areaIndex (2,3,4),true,(45373/250000)⟩,
    ⟨areaIndex (2,4,9),true,(22053/200000)⟩,
    ⟨areaIndex (4,5,7),true,(70133/500000)⟩,
    ⟨areaIndex (1,3,8),true,(2151/20000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[492,
    451,
    10,
    491,
    21,
    14,
    16],⟨areaIndex (6,7,8),true,(6369/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[493,
    452,
    11,
    492,
    21,
    30,
    428],⟨areaIndex (6,7,9),true,(150867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[488,
    442,
    470,
    487,
    28,
    6,
    48],⟨areaIndex (3,4,6),true,(22791/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[489,
    443,
    471,
    488,
    26,
    445,
    9],⟨areaIndex (4,6,7),true,(131527/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[440,
    430,
    53,
    439,
    460,
    455,
    17],⟨areaIndex (1,6,9),true,(105363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[441,
    431,
    54,
    440,
    9,
    24],⟨areaIndex (2,4,9),true,(110273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[442,
    432,
    55,
    441,
    3,
    23],⟨areaIndex (4,6,9),true,(108937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[396,
    431,
    433,
    0,
    359,
    347,
    22],⟨areaIndex (1,2,9),true,(114913/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,2,9),true,(114913/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(108937/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(110273/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(105363/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(131527/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(22791/125000)⟩,
    ⟨areaIndex (6,7,9),true,(150867/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(6369/31250)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 21,[499,
    473,
    3],⟨areaIndex (0,1,9),true,(291363/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[494,
    475,
    12],⟨areaIndex (0,2,8),true,(49587/125000)⟩⟩,
    .regular ⟨.polynomial 23,[495,
    475,
    12],⟨areaIndex (0,2,9),true,(174449/500000)⟩⟩,
    .regular ⟨.polynomial 24,[21,
    489,
    8],⟨areaIndex (0,3,4),true,(383607/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[490,
    478,
    13],⟨areaIndex (0,3,8),true,(196183/500000)⟩⟩,
    .regular ⟨.polynomial 26,[491,
    478,
    13],⟨areaIndex (0,3,9),true,(5306/15625)⟩⟩,
    .regular ⟨.polynomial 27,[24,
    481,
    10],⟨areaIndex (0,4,7),true,(166403/500000)⟩⟩,
    .regular ⟨.polynomial 28,[477,
    24,
    441],⟨areaIndex (0,4,8),true,(91919/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,8),true,(91919/250000)⟩,
    ⟨areaIndex (0,4,7),true,(166403/500000)⟩,
    ⟨areaIndex (0,3,9),true,(5306/15625)⟩,
    ⟨areaIndex (0,3,8),true,(196183/500000)⟩,
    ⟨areaIndex (0,3,4),true,(383607/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(174449/500000)⟩,
    ⟨areaIndex (0,2,8),true,(49587/125000)⟩,
    ⟨areaIndex (0,1,9),true,(291363/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 29,[483,
    482,
    15],⟨areaIndex (0,7,8),true,(24363/62500)⟩⟩,
    .regular ⟨.polynomial 30,[484,
    482,
    15],⟨areaIndex (0,7,9),true,(336867/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[29,
    12,
    444],⟨areaIndex (2,4,8),true,(150829/500000)⟩⟩,
    .regular ⟨.polynomial 36,[445,
    12,
    443],⟨areaIndex (4,6,8),true,(294937/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[446,
    447,
    28],⟨areaIndex (4,7,8),true,(17527/62500)⟩⟩,
    .regular ⟨.polynomial 2,[514,
    33,
    11,
    480,
    504],⟨areaIndex (1,2,8),true,(105659/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[512,
    34,
    5,
    481,
    505],⟨areaIndex (1,7,8),true,(104183/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[507,
    456,
    6,
    466,
    500],⟨areaIndex (2,7,8),true,(96391/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,7,8),true,(96391/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(104183/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(105659/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(17527/62500)⟩,
    ⟨areaIndex (4,6,8),true,(294937/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150829/500000)⟩,
    ⟨areaIndex (0,7,9),true,(336867/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(24363/62500)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 6,[14,
    450,
    486,
    5,
    493],⟨areaIndex (2,8,9),true,(49197/500000)⟩⟩,
    .regular ⟨.polynomial 7,[13,
    491,
    503,
    9,
    500],⟨areaIndex (0,4,6),true,(108281/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[9,
    452,
    488,
    5,
    495],⟨areaIndex (7,8,9),true,(94433/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[167,
    6,
    378,
    459,
    476],⟨areaIndex (4,5,7),true,(140267/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[32,
    454,
    9,
    463,
    464],⟨areaIndex (2,4,9),true,(110281/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    465] ⟨areaIndex (2,3,4),true,(90757/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[522,
    481,
    4,
    521,
    20,
    8,
    11],⟨areaIndex (2,6,8),true,(210713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[523,
    482,
    5,
    522,
    20,
    23,
    2],⟨areaIndex (2,6,9),true,(81457/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,6,9),true,(81457/500000)⟩,
    ⟨areaIndex (2,6,8),true,(210713/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(90757/500000)⟩,
    ⟨areaIndex (2,4,9),true,(110281/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(140267/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(94433/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(108281/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(49197/500000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[524,
    483,
    6,
    523,
    15,
    9,
    11],⟨areaIndex (6,7,8),true,(203809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[519,
    473,
    501,
    518,
    21,
    3,
    79],⟨areaIndex (3,4,6),true,(45583/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[520,
    474,
    502,
    519,
    19,
    476,
    6],⟨areaIndex (4,6,7),true,(16441/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[471,
    461,
    84,
    470,
    5,
    16],⟨areaIndex (2,4,9),true,(55143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[472,
    462,
    85,
    471,
    2,
    16],⟨areaIndex (4,6,9),true,(108939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[426,
    461,
    463,
    0,
    389,
    377,
    15],⟨areaIndex (1,2,9),true,(114917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[427,
    462,
    464,
    1,
    389,
    377,
    15],⟨areaIndex (1,7,9),true,(113967/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[524,
    505,
    8],⟨areaIndex (0,2,8),true,(396713/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,8),true,(396713/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(113967/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(114917/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(108939/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(55143/500000)⟩,
    ⟨areaIndex (4,6,7),true,(16441/125000)⟩,
    ⟨areaIndex (3,4,6),true,(45583/250000)⟩,
    ⟨areaIndex (6,7,8),true,(203809/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 23,[525,
    505,
    8],⟨areaIndex (0,2,9),true,(174457/500000)⟩⟩,
    .regular ⟨.polynomial 24,[15,
    519,
    7],⟨areaIndex (0,3,4),true,(383613/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[509,
    508,
    9],⟨areaIndex (0,7,8),true,(389809/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[18,
    7,
    469],⟨areaIndex (2,4,8),true,(3771/12500)⟩⟩,
    .regular ⟨.polynomial 36,[470,
    7,
    468],⟨areaIndex (4,6,8),true,(294939/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[471,
    472,
    18],⟨areaIndex (4,7,8),true,(280433/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[539,
    22,
    6,
    505,
    529],⟨areaIndex (1,2,8),true,(105663/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[537,
    23,
    4,
    506,
    530],⟨areaIndex (1,7,8),true,(13023/125000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,7,8),true,(13023/125000)⟩,
    ⟨areaIndex (1,2,8),true,(105663/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(280433/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(294939/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(3771/12500)⟩,
    ⟨areaIndex (0,7,8),true,(389809/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(383613/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(174457/500000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 6,[8,
    474,
    510,
    4,
    517],⟨areaIndex (2,8,9),true,(98399/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[7,
    515,
    527,
    33,
    524],⟨areaIndex (0,4,6),true,(54141/500000)⟩⟩,
    .regular ⟨.polynomial 14,[20,
    476,
    6,
    485,
    486],⟨areaIndex (2,4,9),true,(110291/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [7,
    487] ⟨areaIndex (2,3,4),true,(181527/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[544,
    503,
    2,
    543,
    12,
    5,
    8],⟨areaIndex (2,6,8),true,(52681/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[545,
    504,
    3,
    544,
    12,
    15,
    2],⟨areaIndex (2,6,9),true,(40731/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[546,
    505,
    4,
    545,
    11,
    6,
    8],⟨areaIndex (6,7,8),true,(20381/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[547,
    506,
    5,
    546,
    37,
    16,
    482],⟨areaIndex (6,7,9),true,(37717/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,9),true,(37717/250000)⟩,
    ⟨areaIndex (6,7,8),true,(20381/100000)⟩,
    ⟨areaIndex (2,6,9),true,(40731/250000)⟩,
    ⟨areaIndex (2,6,8),true,(52681/250000)⟩,
    ⟨areaIndex (2,3,4),true,(181527/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(110291/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(54141/500000)⟩,
    ⟨areaIndex (2,8,9),true,(98399/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[542,
    496,
    524,
    541,
    14,
    4,
    102],⟨areaIndex (3,4,6),true,(36467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[493,
    483,
    106,
    492,
    5,
    13],⟨areaIndex (2,4,9),true,(55147/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[494,
    484,
    107,
    493,
    1,
    13],⟨areaIndex (4,6,9),true,(5447/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[448,
    483,
    485,
    0,
    411,
    399,
    12],⟨areaIndex (1,2,9),true,(114919/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[545,
    526,
    7],⟨areaIndex (0,2,8),true,(99181/250000)⟩⟩,
    .regular ⟨.polynomial 23,[546,
    526,
    7],⟨areaIndex (0,2,9),true,(87231/250000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    540,
    5],⟨areaIndex (0,3,4),true,(383617/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[530,
    529,
    8],⟨areaIndex (0,7,8),true,(38981/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,7,8),true,(38981/100000)⟩,
    ⟨areaIndex (0,3,4),true,(383617/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(87231/250000)⟩,
    ⟨areaIndex (0,2,8),true,(99181/250000)⟩,
    ⟨areaIndex (1,2,9),true,(114919/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(5447/50000)⟩,
    ⟨areaIndex (2,4,9),true,(55147/500000)⟩,
    ⟨areaIndex (3,4,6),true,(36467/200000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 30,[531,
    529,
    8],⟨areaIndex (0,7,9),true,(84217/250000)⟩⟩,
    .regular ⟨.polynomial 34,[16,
    7,
    491],⟨areaIndex (2,4,8),true,(301693/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[492,
    7,
    490],⟨areaIndex (4,6,8),true,(14747/50000)⟩⟩,
    .regular ⟨.polynomial 2,[560,
    43,
    6,
    526,
    550],⟨areaIndex (1,2,8),true,(52833/500000)⟩⟩,
    .regular ⟨.polynomial 6,[7,
    494,
    530,
    2,
    537],⟨areaIndex (2,8,9),true,(98403/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[17,
    495,
    3,
    504,
    505],⟨areaIndex (2,4,9),true,(110297/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    506] ⟨areaIndex (2,3,4),true,(36307/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[563,
    522,
    21,
    562,
    10,
    3,
    5],⟨areaIndex (2,6,8),true,(210731/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,6,8),true,(210731/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(36307/200000)⟩,
    ⟨areaIndex (2,4,9),true,(110297/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(98403/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(52833/500000)⟩,
    ⟨areaIndex (4,6,8),true,(14747/50000)⟩,
    ⟨areaIndex (2,4,8),true,(301693/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(84217/250000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[564,
    523,
    22,
    563,
    10,
    12,
    2],⟨areaIndex (2,6,9),true,(16293/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[565,
    524,
    23,
    564,
    9,
    25,
    27],⟨areaIndex (6,7,8),true,(203811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[560,
    514,
    542,
    559,
    11,
    3,
    120],⟨areaIndex (3,4,6),true,(2849/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[511,
    501,
    124,
    510,
    4,
    9],⟨areaIndex (2,4,9),true,(110299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[465,
    500,
    502,
    17,
    428,
    416,
    8],⟨areaIndex (1,2,9),true,(114921/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[562,
    543,
    5],⟨areaIndex (0,2,8),true,(396731/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[563,
    543,
    5],⟨areaIndex (0,2,9),true,(34893/100000)⟩⟩,
    .regular ⟨.polynomial 24,[29,
    557,
    4],⟨areaIndex (0,3,4),true,(191809/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,3,4),true,(191809/500000)⟩,
    ⟨areaIndex (0,2,9),true,(34893/100000)⟩,
    ⟨areaIndex (0,2,8),true,(396731/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(114921/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(110299/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(2849/15625)⟩,
    ⟨areaIndex (6,7,8),true,(203811/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(16293/100000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 29,[547,
    546,
    6],⟨areaIndex (0,7,8),true,(389811/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[12,
    5,
    507],⟨areaIndex (2,4,8),true,(150851/500000)⟩⟩,
    .regular ⟨.polynomial 2,[575,
    58,
    4,
    541,
    565],⟨areaIndex (1,2,8),true,(105667/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    509,
    545,
    1,
    552],⟨areaIndex (2,8,9),true,(19681/200000)⟩⟩,
    .regular ⟨.polynomial 14,[13,
    510,
    2,
    519,
    520],⟨areaIndex (2,4,9),true,(110301/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    521] ⟨areaIndex (2,3,4),true,(9077/50000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[578,
    537,
    36,
    577,
    8,
    3,
    4],⟨areaIndex (2,6,8),true,(42147/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[579,
    538,
    37,
    578,
    8,
    10,
    2],⟨areaIndex (2,6,9),true,(162933/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,6,9),true,(162933/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(42147/200000)⟩,
    ⟨areaIndex (2,3,4),true,(9077/50000)⟩,
    ⟨areaIndex (2,4,9),true,(110301/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(19681/200000)⟩,
    ⟨areaIndex (1,2,8),true,(105667/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(150851/500000)⟩,
    ⟨areaIndex (0,7,8),true,(389811/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[574,
    528,
    556,
    573,
    8,
    2,
    134],⟨areaIndex (3,4,6),true,(182337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[525,
    515,
    138,
    524,
    3,
    7],⟨areaIndex (2,4,9),true,(55151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[479,
    514,
    516,
    31,
    442,
    430,
    7],⟨areaIndex (1,2,9),true,(57461/500000)⟩⟩,
    .regular ⟨.polynomial 22,[576,
    557,
    4],⟨areaIndex (0,2,8),true,(79347/200000)⟩⟩,
    .regular ⟨.polynomial 23,[577,
    557,
    4],⟨areaIndex (0,2,9),true,(348933/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[43,
    571,
    4],⟨areaIndex (0,3,4),true,(383619/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[10,
    4,
    520],⟨areaIndex (2,4,8),true,(301707/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[588,
    71,
    3,
    554,
    578],⟨areaIndex (1,2,8),true,(26417/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,2,8),true,(26417/250000)⟩,
    ⟨areaIndex (2,4,8),true,(301707/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(383619/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(348933/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(79347/200000)⟩,
    ⟨areaIndex (1,2,9),true,(57461/500000)⟩,
    ⟨areaIndex (2,4,9),true,(55151/500000)⟩,
    ⟨areaIndex (3,4,6),true,(182337/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 6,[4,
    522,
    558,
    1,
    565],⟨areaIndex (2,8,9),true,(49203/500000)⟩⟩,
    .regular ⟨.polynomial 14,[11,
    523,
    2,
    532,
    533],⟨areaIndex (2,4,9),true,(110303/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    534] ⟨areaIndex (2,3,4),true,(181543/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[591,
    550,
    49,
    590,
    7,
    3,
    4],⟨areaIndex (2,6,8),true,(210737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[592,
    551,
    50,
    591,
    7,
    9,
    2],⟨areaIndex (2,6,9),true,(32587/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[587,
    541,
    569,
    586,
    7,
    2,
    147],⟨areaIndex (3,4,6),true,(91169/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[538,
    528,
    151,
    537,
    3,
    7],⟨areaIndex (2,4,9),true,(3447/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[539,
    529,
    152,
    538,
    1,
    36],⟨areaIndex (4,6,9),true,(108941/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,9),true,(108941/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(3447/31250)⟩,
    ⟨areaIndex (3,4,6),true,(91169/500000)⟩,
    ⟨areaIndex (2,6,9),true,(32587/200000)⟩,
    ⟨areaIndex (2,6,8),true,(210737/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(181543/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(110303/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(49203/500000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[493,
    528,
    530,
    0,
    456,
    444,
    8],⟨areaIndex (1,2,9),true,(114923/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[590,
    571,
    5],⟨areaIndex (0,2,8),true,(396737/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[591,
    571,
    5],⟨areaIndex (0,2,9),true,(69787/200000)⟩⟩,
    .regular ⟨.polynomial 24,[57,
    585,
    5],⟨areaIndex (0,3,4),true,(19181/50000)⟩⟩,
    .regular ⟨.polynomial 34,[11,
    5,
    534],⟨areaIndex (2,4,8),true,(30171/100000)⟩⟩,
    .regular ⟨.polynomial 36,[535,
    5,
    533],⟨areaIndex (4,6,8),true,(294941/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    536,
    572,
    1,
    579],⟨areaIndex (2,8,9),true,(98407/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    577,
    589,
    95,
    586],⟨areaIndex (0,4,6),true,(108283/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,4,6),true,(108283/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(98407/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(294941/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(30171/100000)⟩,
    ⟨areaIndex (0,3,4),true,(19181/50000)⟩,
    ⟨areaIndex (0,2,9),true,(69787/200000)⟩,
    ⟨areaIndex (0,2,8),true,(396737/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(114923/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    548] ⟨areaIndex (2,3,4),true,(36309/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[605,
    564,
    1,
    604,
    7,
    17,
    4],⟨areaIndex (2,6,8),true,(105369/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[606,
    565,
    2,
    605,
    7,
    9,
    11],⟨areaIndex (2,6,9),true,(162937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[551,
    541,
    164,
    550,
    2,
    6],⟨areaIndex (2,4,9),true,(22061/200000)⟩⟩,
    .regular ⟨.polynomial 22,[601,
    582,
    2],⟨areaIndex (0,2,8),true,(198369/500000)⟩⟩,
    .regular ⟨.polynomial 23,[602,
    582,
    2],⟨areaIndex (0,2,9),true,(348937/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    596,
    16],⟨areaIndex (0,3,4),true,(383621/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[7,
    586,
    84],⟨areaIndex (0,4,7),true,(332811/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,4,7),true,(332811/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(383621/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(348937/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(198369/500000)⟩,
    ⟨areaIndex (2,4,9),true,(22061/200000)⟩,
    ⟨areaIndex (2,6,9),true,(162937/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(105369/500000)⟩,
    ⟨areaIndex (2,3,4),true,(36309/200000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 34,[9,
    4,
    546],⟨areaIndex (2,4,8),true,(18857/62500)⟩⟩,
    .regular ⟨.polynomial 2,[614,
    97,
    4,
    580,
    604],⟨areaIndex (1,2,8),true,(105669/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [1,
    558] ⟨areaIndex (2,3,4),true,(90773/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[615,
    574,
    11,
    614,
    6,
    1,
    2],⟨areaIndex (2,6,8),true,(210739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[616,
    575,
    12,
    615,
    6,
    19,
    8],⟨areaIndex (2,6,9),true,(81469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[611,
    565,
    593,
    610,
    5,
    567,
    97],⟨areaIndex (4,6,7),true,(131529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[562,
    552,
    175,
    561,
    3,
    5],⟨areaIndex (2,4,9),true,(55153/500000)⟩⟩,
    .regular ⟨.polynomial 22,[612,
    593,
    3],⟨areaIndex (0,2,8),true,(396739/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,2,8),true,(396739/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(55153/500000)⟩,
    ⟨areaIndex (4,6,7),true,(131529/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(81469/500000)⟩,
    ⟨areaIndex (2,6,8),true,(210739/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(90773/500000)⟩,
    ⟨areaIndex (1,2,8),true,(105669/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(18857/62500)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 23,[613,
    593,
    3],⟨areaIndex (0,2,9),true,(174469/500000)⟩⟩,
    .regular ⟨.polynomial 27,[17,
    596,
    3],⟨areaIndex (0,4,7),true,(83203/250000)⟩⟩,
    .regular ⟨.polynomial 34,[19,
    3,
    556],⟨areaIndex (2,4,8),true,(301713/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[3,
    557,
    593,
    0,
    600],⟨areaIndex (2,8,9),true,(12301/125000)⟩⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [1,
    568] ⟨areaIndex (2,3,4),true,(181547/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[625,
    584,
    21,
    624,
    5,
    11,
    2],⟨areaIndex (2,6,8),true,(10537/50000)⟩⟩,
    .regular ⟨.polynomial 22,[619,
    600,
    0],⟨areaIndex (0,2,8),true,(19837/50000)⟩⟩,
    .regular ⟨.polynomial 34,[3,
    8,
    561],⟨areaIndex (2,4,8),true,(150857/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,4,8),true,(150857/500000)⟩,
    ⟨areaIndex (0,2,8),true,(19837/50000)⟩,
    ⟨areaIndex (2,6,8),true,(10537/50000)⟩,
    ⟨areaIndex (2,3,4),true,(181547/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(12301/125000)⟩,
    ⟨areaIndex (2,4,8),true,(301713/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(83203/250000)⟩,
    ⟨areaIndex (0,2,9),true,(174469/500000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def bounds : List Endpoint := state69

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage23Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed69 S ht hg hbox hs,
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
      clause34_holds S hs,
      clause35_holds S hs,
      clause36_holds S hs,
      clause37_holds S hs,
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
  exact h70

theorem bound279 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(188247/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound401 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(73957/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound470 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(301383/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound472 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(301383/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound854 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(39769/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1047 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,8,9),true,(23713/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1085 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(2449/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1117 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,4,8),true,(70213/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1169 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(105363/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1180 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(291363/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1185 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(196183/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1186 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(5306/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,8),true,(91919/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,7,8),true,(96391/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(113967/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1256 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,7,8),true,(280433/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1301 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(84217/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1337 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(389811/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1393 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(114923/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1399 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,6,8),true,(294941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1421 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(383621/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1440 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(174469/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1441 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(83203/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1445 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(181547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1447 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(19837/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1448 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(150857/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Areas
