module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 122 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Areas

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
local notation "facts" => Context46.facts

theorem previous121 (hg : AllHold (SFact.Holds W) Context46.given) :
    AllHold (SFact.Holds W) Context45.given := by
  have hn : Context45.given.all (Context46.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(26656127451/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (26656127451/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),false,(22262037227/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,5) true false [((1),[1,5]),
    ((-1),[0,1])] (22262037227/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),false,(17460293459/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,6) true false [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6])] (17460293459/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(148397/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound262 S ht (previous121 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(349179/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2456 S ht (previous121 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(44459237641/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (44459237641/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(69583/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2390 S ht (previous121 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(590963538843/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (590963538843/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(514803637/781250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (514803637/781250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(221620925351/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (221620925351/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(3497832573/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (3497832573/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(429441/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2469 S ht (previous121 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(11066080937/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (11066080937/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(11371/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2444 S ht (previous121 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(178123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2470 S ht (previous121 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(456026260771/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (456026260771/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(34209/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2475 S ht (previous121 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(8272051539/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (8272051539/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),false,(133210758171/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,5) true false [((1),[4,5]),
    ((-1),[0,4])] (133210758171/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),false,(28849014921/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,6) false false [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6])] (28849014921/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(337839/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2487 S ht (previous121 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(716828278663/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (716828278663/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(105607/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound269 S ht (previous121 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),false,(12101138021/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,6) false false [((1),[5,6]),
    ((-1),[0,6])] (12101138021/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(277691660047/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (277691660047/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(39934900801/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (39934900801/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(229361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2460 S ht (previous121 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(165857581587/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (165857581587/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(75791/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound764 S ht (previous121 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279763/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2471 S ht (previous121 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(367250395213/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (367250395213/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(321467/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2401 S ht (previous121 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(2279024329/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (2279024329/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(176874077121/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (176874077121/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(167983219923/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (167983219923/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(24143/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2408 S ht (previous121 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(9937/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2482 S ht (previous121 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(55269/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2443 S ht (previous121 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(69513/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2479 S ht (previous121 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),false,(391148512627/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,5) true false [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((1),[])] (391148512627/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(6081/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2451 S ht (previous121 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(91473/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2463 S ht (previous121 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(389984442213/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (389984442213/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(502136611707/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (502136611707/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(144442338033/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (144442338033/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(135467/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2373 S ht (previous121 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(143897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2484 S ht (previous121 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(111350056011/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (111350056011/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(588146967837/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (588146967837/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(49929/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage121Areas.bound2305 S ht (previous121 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given)
    (hbox : Box.Holds Stage122Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(49929/500000)⟩,
    ⟨areaIndex (4,7,8),false,(588146967837/1000000000000)⟩,
    ⟨areaIndex (4,6,8),false,(111350056011/250000000000)⟩,
    ⟨areaIndex (4,6,7),true,(143897/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(135467/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(144442338033/1000000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(502136611707/1000000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(389984442213/1000000000000)⟩,
    ⟨areaIndex (3,4,7),true,(91473/500000)⟩,
    ⟨areaIndex (3,4,6),true,(6081/40000)⟩,
    ⟨areaIndex (3,4,5),false,(391148512627/1000000000000)⟩,
    ⟨areaIndex (3,4,5),true,(69513/500000)⟩,
    ⟨areaIndex (2,7,8),true,(55269/500000)⟩,
    ⟨areaIndex (2,6,7),true,(9937/100000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(24143/200000)⟩,
    ⟨areaIndex (2,3,7),false,(167983219923/1000000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(176874077121/250000000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(2279024329/5000000000)⟩,
    ⟨areaIndex (1,4,5),true,(321467/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(367250395213/1000000000000)⟩,
    ⟨areaIndex (1,3,5),true,(279763/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(75791/250000)⟩,
    ⟨areaIndex (0,7,8),false,(165857581587/200000000000)⟩,
    ⟨areaIndex (0,7,8),true,(229361/500000)⟩,
    ⟨areaIndex (0,6,8),false,(39934900801/125000000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),false,(277691660047/500000000000)⟩,
    ⟨areaIndex (0,5,6),false,(12101138021/62500000000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(105607/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(716828278663/1000000000000)⟩,
    ⟨areaIndex (0,4,7),true,(337839/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(28849014921/125000000000)⟩,
    ⟨areaIndex (0,4,5),false,(133210758171/500000000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(8272051539/15625000000)⟩,
    ⟨areaIndex (0,3,8),true,(34209/125000)⟩,
    ⟨areaIndex (0,3,7),false,(456026260771/1000000000000)⟩,
    ⟨areaIndex (0,3,7),true,(178123/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(11371/62500)⟩,
    ⟨areaIndex (0,2,8),false,(11066080937/12500000000)⟩,
    ⟨areaIndex (0,2,8),true,(429441/1000000)⟩,
    ⟨areaIndex (0,2,7),false,(3497832573/10000000000)⟩,
    ⟨areaIndex (0,2,5),false,(221620925351/500000000000)⟩,
    ⟨areaIndex (0,2,4),false,(514803637/781250000)⟩,
    ⟨areaIndex (0,2,3),false,(590963538843/1000000000000)⟩,
    ⟨areaIndex (0,2,3),true,(69583/200000)⟩,
    ⟨areaIndex (0,1,8),false,(44459237641/62500000000)⟩,
    ⟨areaIndex (0,1,8),true,(349179/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(148397/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(17460293459/100000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),false,(22262037227/100000000000)⟩,
    ⟨areaIndex (0,1,4),false,(26656127451/62500000000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,3,7) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,4,5) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (4,7,8) 9
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨2,0,1,3,7⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,0,1,2,3⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨7,0,1,3,4⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,0,1,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨8,0,2,3,4⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨0,2,3,6,7⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,0,3,4,5⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨4,0,3,5,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨0,3,4,6,7⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨0,3,6,7,8⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨7,2,3,4,6⟩
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def terms22 : SignedPoly := [((1),[(4,7,8)]),
    ((-1),[(3,7,8)]),
    ((-279/625),[])]
def clause22 : Clause := [(terms22.index facts).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,7,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-1),[(0,1,3),
    (0,3,7)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(0,1,7)])]
def clause23 : Clause := [(terms23.index facts).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((-1),[(3,4,8),
    (0,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause24 : Clause := [(terms24.index facts).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation25 : Relation := .affine (0,1,3,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,2,3,6)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (0,2,6,8)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,3,6,7)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,3,7,8)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (0,4,6,7)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,2,5,6)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,3,5,6)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,4,5,6)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (3,4,7,8)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨7,0,1,3,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨6,0,3,4,7⟩
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨6,1,2,3,4⟩
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨6,1,2,3,7⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨2,1,6,7,8⟩
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨7,1,3,4,6⟩
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨6,2,3,4,5⟩
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨6,2,3,5,7⟩
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def terms46 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause46 : Clause := [(terms46.index facts).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .affine (0,2,5,6)
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .affine (0,5,6,7)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .affine (1,4,6,8)
def clause49 : Clause := [(relation49.index facts false).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel)

def relation50 : Relation := .plucker ⟨6,0,1,2,4⟩
def clause50 : Clause := [(relation50.index facts true).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 :=
  UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel)

def relation51 : Relation := .plucker ⟨0,1,3,6,7⟩
def clause51 : Clause := [(relation51.index facts true).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel)

def relation52 : Relation := .plucker ⟨6,0,2,4,5⟩
def clause52 : Clause := [(relation52.index facts false).getD []]
theorem clause52_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause52 :=
  UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel)

def relation53 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause53 : Clause := [(relation53.index facts false).getD []]
theorem clause53_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause53 :=
  UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel)

def relation54 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause54 : Clause := [(relation54.index facts true).getD []]
theorem clause54_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause54 :=
  UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel)

def relation55 : Relation := .plucker ⟨3,1,6,7,8⟩
def clause55 : Clause := [(relation55.index facts false).getD []]
theorem clause55_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause55 :=
  UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel)

def relation56 : Relation := .plucker ⟨6,2,4,5,7⟩
def clause56 : Clause := [(relation56.index facts false).getD []]
theorem clause56_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause56 :=
  UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel)

def relation57 : Relation := .affine (0,2,4,6)
def clause57 : Clause := [(relation57.index facts true).getD []]
theorem clause57_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause57 :=
  UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel)

def relation58 : Relation := .affine (0,6,7,8)
def clause58 : Clause := [(relation58.index facts true).getD []]
theorem clause58_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause58 :=
  UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel)

def relation59 : Relation := .affine (2,4,5,6)
def clause59 : Clause := [(relation59.index facts false).getD []]
theorem clause59_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause59 :=
  UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel)

def relation60 : Relation := .affine (3,4,6,7)
def clause60 : Clause := [(relation60.index facts true).getD []]
theorem clause60_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause60 :=
  UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel)

def relation61 : Relation := .affine (4,5,6,7)
def clause61 : Clause := [(relation61.index facts true).getD []]
theorem clause61_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause61 :=
  UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel)

def relation62 : Relation := .plucker ⟨6,0,2,3,7⟩
def clause62 : Clause := [(relation62.index facts false).getD []]
theorem clause62_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause62 :=
  UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel)

def relation63 : Relation := .plucker ⟨4,0,2,5,8⟩
def clause63 : Clause := [(relation63.index facts false).getD []]
theorem clause63_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause63 :=
  UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel)

def relation64 : Relation := .plucker ⟨0,3,4,7,8⟩
def clause64 : Clause := [(relation64.index facts true).getD []]
theorem clause64_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause64 :=
  UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel)

def relation65 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause65 : Clause := [(relation65.index facts true).getD []]
theorem clause65_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause65 :=
  UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel)

def relation66 : Relation := .plucker ⟨7,1,3,6,8⟩
def clause66 : Clause := [(relation66.index facts false).getD []]
theorem clause66_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause66 :=
  UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel)

def relation67 : Relation := .affine (0,2,3,7)
def clause67 : Clause := [(relation67.index facts true).getD []]
theorem clause67_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause67 :=
  UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel)

def relation68 : Relation := .plucker ⟨6,0,3,7,8⟩
def clause68 : Clause := [(relation68.index facts true).getD []]
theorem clause68_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause68 :=
  UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel)

def relation69 : Relation := .plucker ⟨3,2,4,6,7⟩
def clause69 : Clause := [(relation69.index facts false).getD []]
theorem clause69_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause69 :=
  UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel)

def relation70 : Relation := .plucker ⟨3,2,6,7,8⟩
def clause70 : Clause := [(relation70.index facts false).getD []]
theorem clause70_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause70 :=
  UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel)

def relation71 : Relation := .plucker ⟨7,2,3,6,8⟩
def clause71 : Clause := [(relation71.index facts false).getD []]
theorem clause71_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause71 :=
  UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel)

def relation72 : Relation := .affine (0,1,4,6)
def clause72 : Clause := [(relation72.index facts true).getD []]
theorem clause72_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause72 :=
  UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel)

def relation73 : Relation := .affine (3,4,6,8)
def clause73 : Clause := [(relation73.index facts false).getD []]
theorem clause73_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause73 :=
  UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel)

def relation74 : Relation := .plucker ⟨6,0,1,2,5⟩
def clause74 : Clause := [(relation74.index facts false).getD []]
theorem clause74_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause74 :=
  UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel)

def relation75 : Relation := .plucker ⟨6,0,1,2,8⟩
def clause75 : Clause := [(relation75.index facts true).getD []]
theorem clause75_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause75 :=
  UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel)

def relation76 : Relation := .plucker ⟨6,0,1,4,5⟩
def clause76 : Clause := [(relation76.index facts true).getD []]
theorem clause76_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause76 :=
  UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel)

def relation77 : Relation := .plucker ⟨6,0,2,3,4⟩
def clause77 : Clause := [(relation77.index facts false).getD []]
theorem clause77_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause77 :=
  UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel)

def relation78 : Relation := .plucker ⟨6,0,2,3,8⟩
def clause78 : Clause := [(relation78.index facts false).getD []]
theorem clause78_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause78 :=
  UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel)

def relation79 : Relation := .plucker ⟨6,0,2,4,8⟩
def clause79 : Clause := [(relation79.index facts true).getD []]
theorem clause79_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause79 :=
  UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel)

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
    clause37,
    clause38,
    clause39,
    clause40,
    clause41,
    clause42,
    clause43,
    clause44,
    clause45,
    clause46,
    clause47,
    clause48,
    clause49,
    clause50,
    clause51,
    clause52,
    clause53,
    clause54,
    clause55,
    clause56,
    clause57,
    clause58,
    clause59,
    clause60,
    clause61,
    clause62,
    clause63,
    clause64,
    clause65,
    clause66,
    clause67,
    clause68,
    clause69,
    clause70,
    clause71,
    clause72,
    clause73,
    clause74,
    clause75,
    clause76,
    clause77,
    clause78,
    clause79]

def steps0 : List Step := [.regular ⟨.polynomial 0,[48,
    50,
    36],⟨areaIndex (3,6,7),false,(270027/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[28,
    27,
    25],⟨areaIndex (4,5,6),false,(53961/200000)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    2,
    4],⟨areaIndex (4,7,8),true,(142929/500000)⟩⟩,
    .regular ⟨.polynomial 3,[70,
    26,
    61,
    34,
    57],⟨areaIndex (1,2,3),true,(11723/100000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    27,
    53,
    35,
    33],⟨areaIndex (0,2,7),true,(7987/62500)⟩⟩,
    .regular ⟨.polynomial 4,[66,
    28,
    54,
    36,
    59],⟨areaIndex (1,3,7),true,(134173/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[73,
    24,
    59,
    37,
    60],⟨areaIndex (1,2,8),true,(143569/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[68,
    21,
    49,
    1,
    55],⟨areaIndex (1,4,7),true,(39733/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,4,7),true,(39733/250000)⟩,
    ⟨areaIndex (1,2,8),true,(143569/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(134173/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(7987/62500)⟩,
    ⟨areaIndex (1,2,3),true,(11723/100000)⟩,
    ⟨areaIndex (4,7,8),true,(142929/500000)⟩,
    ⟨areaIndex (4,5,6),false,(53961/200000)⟩,
    ⟨areaIndex (3,6,7),false,(270027/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[74,
    18,
    55,
    2,
    56],⟨areaIndex (1,3,8),true,(68709/500000)⟩⟩,
    .regular ⟨.polynomial 8,[67,
    21,
    60,
    30,
    55],⟨areaIndex (2,3,4),true,(44967/200000)⟩⟩,
    .regular ⟨.polynomial 9,[63,
    22,
    50,
    31,
    56],⟨areaIndex (2,4,8),true,(50079/200000)⟩⟩,
    .regular ⟨.polynomial 10,[69,
    47,
    6,
    61,
    59],⟨areaIndex (0,2,6),true,(97013/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[70,
    22,
    59,
    35,
    60],⟨areaIndex (2,3,8),true,(126763/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[63,
    21,
    52,
    28,
    56],⟨areaIndex (3,5,6),true,(115847/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[65,
    21,
    59,
    26,
    30],⟨areaIndex (0,4,8),true,(13699/125000)⟩⟩,
    .regular ⟨.polynomial 14,[66,
    51,
    65,
    57,
    63],⟨areaIndex (0,4,6),true,(53/500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,6),true,(53/500)⟩,
    ⟨areaIndex (0,4,8),true,(13699/125000)⟩,
    ⟨areaIndex (3,5,6),true,(115847/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(126763/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(97013/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(50079/200000)⟩,
    ⟨areaIndex (2,3,4),true,(44967/200000)⟩,
    ⟨areaIndex (1,3,8),true,(68709/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 15,[67,
    26,
    65,
    28,
    29],⟨areaIndex (0,3,8),true,(298249/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[68,
    27,
    66,
    29,
    63],⟨areaIndex (3,4,7),true,(219701/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[60,
    30,
    3,
    0,
    22],⟨areaIndex (0,3,4),true,(100599/500000)⟩⟩,
    .regular ⟨.polynomial 17,[69,
    53,
    2,
    55,
    67],⟨areaIndex (0,6,8),true,(154373/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[50,
    32,
    11,
    37,
    31],⟨areaIndex (1,3,4),true,(19349/100000)⟩⟩,
    .regular ⟨.polynomial 19,[0,
    28,
    49,
    33,
    37],⟨areaIndex (1,4,8),true,(275301/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[1,
    29,
    50,
    34,
    47],⟨areaIndex (3,4,5),true,(38051/250000)⟩⟩,
    .regular ⟨.polynomial 20,[51,
    20,
    15,
    30,
    48],⟨areaIndex (4,5,7),true,(150777/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,7),true,(150777/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(38051/250000)⟩,
    ⟨areaIndex (1,4,8),true,(275301/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(19349/100000)⟩,
    ⟨areaIndex (0,6,8),true,(154373/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(100599/500000)⟩,
    ⟨areaIndex (3,4,7),true,(219701/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(298249/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 21,[47,
    30,
    43,
    6,
    23],⟨areaIndex (2,4,7),true,(130409/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[34],⟨areaIndex (4,7,8),true,(301957/1000000)⟩⟩,
    .support 23 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [92,
    74] ⟨areaIndex (0,1,7),true,(154629/1000000)⟩,
    .support 24 ⟨areaIndex (3,4,8),areaIndex (0,3,8),areaIndex (0,4,8),(1023/1000)⟩ [39,
    73] ⟨areaIndex (0,4,8),true,(26923/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,3,false⟩,[93,
    54,
    12,
    91,
    94,
    7],⟨areaIndex (1,3,6),true,(25757/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,1,8,false⟩,[94,
    55,
    13,
    92,
    89,
    7],⟨areaIndex (1,6,8),true,(13617/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[95,
    56,
    14,
    93,
    88,
    26,
    20],⟨areaIndex (2,3,6),true,(38199/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[96,
    57,
    15,
    94,
    26,
    62,
    6],⟨areaIndex (2,6,7),true,(108743/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,6,7),true,(108743/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(38199/200000)⟩,
    ⟨areaIndex (1,6,8),true,(13617/100000)⟩,
    ⟨areaIndex (1,3,6),true,(25757/250000)⟩,
    ⟨areaIndex (0,4,8),true,(26923/200000)⟩,
    ⟨areaIndex (0,1,7),true,(154629/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(301957/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(130409/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[97,
    58,
    16,
    95,
    85,
    25,
    21],⟨areaIndex (2,6,8),true,(114599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[98,
    59,
    17,
    96,
    82,
    27,
    15],⟨areaIndex (3,6,7),true,(100623/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[93,
    4,
    14,
    97,
    79,
    62,
    41],⟨areaIndex (4,5,6),true,(7129/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[90,
    55,
    74,
    23,
    16,
    25,
    12],⟨areaIndex (3,4,6),true,(177723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[91,
    56,
    75,
    24,
    78,
    11,
    12],⟨areaIndex (4,6,7),true,(178389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[85,
    3,
    73,
    87,
    18,
    79],⟨areaIndex (0,4,6),true,(13741/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,3,true⟩,[86,
    4,
    74,
    88,
    95,
    61],⟨areaIndex (2,3,6),false,(330961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,4,true⟩,[87,
    5,
    75,
    89,
    95,
    29,
    14],⟨areaIndex (2,4,6),false,(39717/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,6),false,(39717/125000)⟩,
    ⟨areaIndex (2,3,6),false,(330961/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(13741/125000)⟩,
    ⟨areaIndex (4,6,7),true,(178389/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(177723/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(7129/50000)⟩,
    ⟨areaIndex (3,6,7),true,(100623/500000)⟩,
    ⟨areaIndex (2,6,8),true,(114599/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,7,3),6,2,7,true⟩,[88,
    6,
    76,
    90,
    94,
    62],⟨areaIndex (2,6,7),false,(1931/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,3,8,true⟩,[89,
    7,
    77,
    91,
    87,
    50],⟨areaIndex (3,6,8),false,(342937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,4,8,true⟩,[90,
    8,
    78,
    92,
    14,
    54,
    16],⟨areaIndex (4,6,8),true,(198187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[80,
    44,
    79,
    82,
    110,
    75,
    74],⟨areaIndex (1,2,6),true,(2003/15625)⟩⟩,
    .regular ⟨.polynomial 25,[94,
    107,
    15],⟨areaIndex (0,1,3),true,(72257/250000)⟩⟩,
    .regular ⟨.polynomial 26,[95,
    33,
    14],⟨areaIndex (0,2,3),true,(23813/62500)⟩⟩,
    .regular ⟨.polynomial 27,[34,
    26,
    13],⟨areaIndex (0,2,8),true,(60073/125000)⟩⟩,
    .regular ⟨.polynomial 28,[97,
    83,
    13],⟨areaIndex (0,3,7),true,(193623/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7),true,(193623/500000)⟩,
    ⟨areaIndex (0,2,8),true,(60073/125000)⟩,
    ⟨areaIndex (0,2,3),true,(23813/62500)⟩,
    ⟨areaIndex (0,1,3),true,(72257/250000)⟩,
    ⟨areaIndex (1,2,6),true,(2003/15625)⟩,
    ⟨areaIndex (4,6,8),true,(198187/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(342937/1000000)⟩,
    ⟨areaIndex (2,6,7),false,(1931/8000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[0,
    31,
    57],⟨areaIndex (0,7,8),true,(135263/250000)⟩⟩,
    .regular ⟨.polynomial 30,[11,
    85,
    12],⟨areaIndex (0,4,7),true,(381317/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[74,
    6,
    70],⟨areaIndex (1,2,5),true,(19637/62500)⟩⟩,
    .regular ⟨.polynomial 32,[75,
    22,
    37],⟨areaIndex (1,3,5),true,(499/1600)⟩⟩,
    .regular ⟨.polynomial 33,[76,
    78,
    17],⟨areaIndex (1,4,5),true,(16429/50000)⟩⟩,
    .regular ⟨.polynomial 34,[35,
    62,
    65],⟨areaIndex (4,7,8),true,(177129/500000)⟩⟩,
    .regular ⟨.polynomial 3,[121,
    77,
    8,
    85,
    108],⟨areaIndex (1,2,3),true,(31507/250000)⟩⟩,
    .regular ⟨.polynomial 4,[28,
    78,
    7,
    86,
    84],⟨areaIndex (0,2,7),true,(6861/50000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,7),true,(6861/50000)⟩,
    ⟨areaIndex (1,2,3),true,(31507/250000)⟩,
    ⟨areaIndex (4,7,8),true,(177129/500000)⟩,
    ⟨areaIndex (1,4,5),true,(16429/50000)⟩,
    ⟨areaIndex (1,3,5),true,(499/1600)⟩,
    ⟨areaIndex (1,2,5),true,(19637/62500)⟩,
    ⟨areaIndex (0,4,7),true,(381317/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(135263/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 4,[29,
    79,
    8,
    87,
    110],⟨areaIndex (1,3,7),true,(144073/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[12,
    67,
    40,
    0,
    105],⟨areaIndex (1,3,8),true,(153169/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[31,
    68,
    9,
    1,
    106],⟨areaIndex (1,7,8),true,(202469/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[13,
    71,
    40,
    46,
    105],⟨areaIndex (2,3,4),true,(124483/500000)⟩⟩,
    .regular ⟨.polynomial 9,[13,
    72,
    32,
    47,
    106],⟨areaIndex (2,4,8),true,(571/2000)⟩⟩,
    .regular ⟨.polynomial 10,[15,
    97,
    5,
    111,
    109],⟨areaIndex (0,2,6),true,(21137/200000)⟩⟩,
    .regular ⟨.polynomial 11,[16,
    72,
    45,
    85,
    110],⟨areaIndex (2,3,8),true,(34631/250000)⟩⟩,
    .regular ⟨.polynomial 36,[7,
    73,
    14,
    86,
    111],⟨areaIndex (2,7,8),true,(138323/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,7,8),true,(138323/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(34631/250000)⟩,
    ⟨areaIndex (0,2,6),true,(21137/200000)⟩,
    ⟨areaIndex (2,4,8),true,(571/2000)⟩,
    ⟨areaIndex (2,3,4),true,(124483/500000)⟩,
    ⟨areaIndex (1,7,8),true,(202469/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(153169/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(144073/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 37,[114,
    27,
    100,
    28,
    63],⟨areaIndex (0,4,6),true,(15331/125000)⟩⟩,
    .regular ⟨.polynomial 15,[46,
    75,
    17,
    77,
    78],⟨areaIndex (0,3,8),true,(16251/50000)⟩⟩,
    .regular ⟨.polynomial 15,[47,
    76,
    18,
    78,
    112],⟨areaIndex (3,4,7),true,(119711/500000)⟩⟩,
    .regular ⟨.polynomial 16,[17,
    79,
    39,
    0,
    71],⟨areaIndex (0,3,4),true,(58921/250000)⟩⟩,
    .regular ⟨.polynomial 17,[118,
    19,
    2,
    104,
    116],⟨areaIndex (0,6,8),true,(88311/500000)⟩⟩,
    .regular ⟨.polynomial 38,[25,
    33,
    95,
    38,
    29],⟨areaIndex (1,3,6),true,(63803/500000)⟩⟩,
    .regular ⟨.polynomial 39,[26,
    36,
    0,
    38,
    31],⟨areaIndex (1,6,7),true,(29969/250000)⟩⟩,
    .regular ⟨.polynomial 40,[27,
    28,
    97,
    38,
    31],⟨areaIndex (1,6,8),true,(36761/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,6,8),true,(36761/250000)⟩,
    ⟨areaIndex (1,6,7),true,(29969/250000)⟩,
    ⟨areaIndex (1,3,6),true,(63803/500000)⟩,
    ⟨areaIndex (0,6,8),true,(88311/500000)⟩,
    ⟨areaIndex (0,3,4),true,(58921/250000)⟩,
    ⟨areaIndex (3,4,7),true,(119711/500000)⟩,
    ⟨areaIndex (0,3,8),true,(16251/50000)⟩,
    ⟨areaIndex (0,4,6),true,(15331/125000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 41,[28,
    8,
    103,
    39,
    31],⟨areaIndex (1,2,8),true,(16177/100000)⟩⟩,
    .regular ⟨.polynomial 18,[21,
    85,
    15,
    50,
    84],⟨areaIndex (1,3,4),true,(219713/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[0,
    81,
    21,
    86,
    99],⟨areaIndex (3,4,5),true,(19807/125000)⟩⟩,
    .regular ⟨.polynomial 42,[18,
    38,
    4,
    8,
    74],⟨areaIndex (1,4,7),true,(50367/250000)⟩⟩,
    .regular ⟨.polynomial 43,[2,
    86,
    19,
    88,
    89],⟨areaIndex (1,3,8),true,(77733/500000)⟩⟩,
    .regular ⟨.polynomial 20,[24,
    23,
    1,
    84,
    102],⟨areaIndex (4,5,7),true,(191009/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[47,
    43,
    98,
    42,
    38],⟨areaIndex (3,5,6),true,(5509/40000)⟩⟩,
    .regular ⟨.polynomial 21,[102,
    42,
    47,
    12,
    78],⟨areaIndex (2,4,7),true,(4933/31250)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,7),true,(4933/31250)⟩,
    ⟨areaIndex (3,5,6),true,(5509/40000)⟩,
    ⟨areaIndex (4,5,7),true,(191009/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(77733/500000)⟩,
    ⟨areaIndex (1,4,7),true,(50367/250000)⟩,
    ⟨areaIndex (3,4,5),true,(19807/125000)⟩,
    ⟨areaIndex (1,3,4),true,(219713/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(16177/100000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 45,[100,
    46,
    48,
    1,
    41],⟨areaIndex (5,6,7),true,(50901/500000)⟩⟩,
    .support 23 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [36,
    129] ⟨areaIndex (0,1,7),true,(80093/500000)⟩,
    .support 46 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [39,
    117] ⟨areaIndex (0,4,8),true,(136293/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[148,
    109,
    18,
    146,
    37,
    28,
    23],⟨areaIndex (2,3,6),true,(104217/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[149,
    110,
    19,
    147,
    28,
    115,
    4],⟨areaIndex (2,6,7),true,(7299/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[150,
    111,
    20,
    148,
    38,
    12,
    24],⟨areaIndex (2,6,8),true,(64567/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[151,
    112,
    21,
    149,
    38,
    29,
    19],⟨areaIndex (3,6,7),true,(217889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[152,
    113,
    22,
    150,
    21,
    10,
    99],⟨areaIndex (3,6,8),true,(351/1600)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8),true,(351/1600)⟩,
    ⟨areaIndex (3,6,7),true,(217889/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(64567/250000)⟩,
    ⟨areaIndex (2,6,7),true,(7299/62500)⟩,
    ⟨areaIndex (2,3,6),true,(104217/500000)⟩,
    ⟨areaIndex (0,4,8),true,(136293/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(80093/500000)⟩,
    ⟨areaIndex (5,6,7),true,(50901/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[147,
    16,
    19,
    151,
    133,
    35,
    95],⟨areaIndex (4,5,6),true,(37873/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[144,
    109,
    128,
    27,
    21,
    29,
    14],⟨areaIndex (3,4,6),true,(3873/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[145,
    110,
    129,
    28,
    40,
    10,
    12],⟨areaIndex (4,6,7),true,(106323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[139,
    4,
    127,
    141,
    23,
    41],⟨areaIndex (0,4,6),true,(31457/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,1,8,true⟩,[140,
    5,
    128,
    142,
    151,
    15,
    33],⟨areaIndex (1,6,8),false,(174107/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,4,true⟩,[141,
    6,
    129,
    143,
    149,
    33,
    13],⟨areaIndex (2,4,6),false,(307217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,4,8,true⟩,[142,
    7,
    130,
    144,
    11,
    106,
    40],⟨areaIndex (4,6,8),true,(104923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[132,
    14,
    131,
    134,
    162,
    44,
    126],⟨areaIndex (1,2,6),true,(130039/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,2,6),true,(130039/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(104923/500000)⟩,
    ⟨areaIndex (2,4,6),false,(307217/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(174107/500000)⟩,
    ⟨areaIndex (0,4,6),true,(31457/250000)⟩,
    ⟨areaIndex (4,6,7),true,(106323/500000)⟩,
    ⟨areaIndex (3,4,6),true,(3873/20000)⟩,
    ⟨areaIndex (4,5,6),true,(37873/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 25,[146,
    159,
    26],⟨areaIndex (0,1,3),true,(156803/500000)⟩⟩,
    .regular ⟨.polynomial 26,[147,
    35,
    13],⟨areaIndex (0,2,3),true,(407119/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[137,
    36,
    118],⟨areaIndex (0,2,5),true,(58337/200000)⟩⟩,
    .regular ⟨.polynomial 27,[37,
    30,
    13],⟨areaIndex (0,2,8),true,(21623/40000)⟩⟩,
    .regular ⟨.polynomial 28,[150,
    136,
    13],⟨areaIndex (0,3,7),true,(403889/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[0,
    35,
    110],⟨areaIndex (0,7,8),true,(292233/500000)⟩⟩,
    .regular ⟨.polynomial 30,[10,
    138,
    11],⟨areaIndex (0,4,7),true,(215737/500000)⟩⟩,
    .regular ⟨.polynomial 48,[142,
    139,
    22],⟨areaIndex (0,5,7),true,(143901/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,7),true,(143901/500000)⟩,
    ⟨areaIndex (0,4,7),true,(215737/500000)⟩,
    ⟨areaIndex (0,7,8),true,(292233/500000)⟩,
    ⟨areaIndex (0,3,7),true,(403889/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(21623/40000)⟩,
    ⟨areaIndex (0,2,5),true,(58337/200000)⟩,
    ⟨areaIndex (0,2,3),true,(407119/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(156803/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 31,[128,
    8,
    124],⟨areaIndex (1,2,5),true,(316039/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[129,
    131,
    16],⟨areaIndex (1,4,5),true,(84373/250000)⟩⟩,
    .regular ⟨.polynomial 49,[132,
    13,
    111],⟨areaIndex (1,4,8),false,(140123/200000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    116,
    119],⟨areaIndex (4,7,8),true,(373979/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[175,
    131,
    10,
    139,
    162],⟨areaIndex (1,2,3),true,(132971/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[27,
    132,
    8,
    140,
    138],⟨areaIndex (0,2,7),true,(71421/500000)⟩⟩,
    .regular ⟨.polynomial 4,[28,
    133,
    9,
    141,
    164],⟨areaIndex (1,3,7),true,(5999/40000)⟩⟩,
    .regular ⟨.polynomial 50,[49,
    137,
    19,
    15,
    173],⟨areaIndex (2,4,6),true,(37501/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,6),true,(37501/250000)⟩,
    ⟨areaIndex (1,3,7),true,(5999/40000)⟩,
    ⟨areaIndex (0,2,7),true,(71421/500000)⟩,
    ⟨areaIndex (1,2,3),true,(132971/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(373979/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(140123/200000)⟩,
    ⟨areaIndex (1,4,5),true,(84373/250000)⟩,
    ⟨areaIndex (1,2,5),true,(316039/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 5,[179,
    48,
    12,
    143,
    166],⟨areaIndex (1,2,8),true,(22563/125000)⟩⟩,
    .regular ⟨.polynomial 51,[16,
    149,
    31,
    163,
    161],⟨areaIndex (0,1,6),true,(96623/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[32,
    124,
    12,
    3,
    162],⟨areaIndex (1,7,8),true,(224883/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[17,
    127,
    47,
    52,
    161],⟨areaIndex (2,3,4),true,(13811/50000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    128,
    33,
    53,
    162],⟨areaIndex (2,4,8),true,(64109/200000)⟩⟩,
    .regular ⟨.polynomial 10,[19,
    153,
    7,
    167,
    165],⟨areaIndex (0,2,6),true,(28039/250000)⟩⟩,
    .regular ⟨.polynomial 11,[20,
    128,
    52,
    141,
    166],⟨areaIndex (2,3,8),true,(149309/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[9,
    129,
    17,
    142,
    167],⟨areaIndex (2,7,8),true,(37081/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,7,8),true,(37081/250000)⟩,
    ⟨areaIndex (2,3,8),true,(149309/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(28039/250000)⟩,
    ⟨areaIndex (2,4,8),true,(64109/200000)⟩,
    ⟨areaIndex (2,3,4),true,(13811/50000)⟩,
    ⟨areaIndex (1,7,8),true,(224883/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(96623/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(22563/125000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 52,[2,
    31,
    28,
    140,
    26],⟨areaIndex (0,5,6),true,(18679/200000)⟩⟩,
    .regular ⟨.polynomial 53,[22,
    38,
    21,
    166,
    177],⟨areaIndex (0,5,8),true,(136623/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[172,
    31,
    158,
    32,
    121],⟨areaIndex (0,4,6),true,(34983/250000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    133,
    22,
    135,
    136],⟨areaIndex (0,3,8),true,(345151/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[56,
    134,
    23,
    136,
    170],⟨areaIndex (3,4,7),true,(254251/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[22,
    137,
    42,
    0,
    129],⟨areaIndex (0,3,4),true,(263597/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[25,
    4,
    2,
    22,
    159],⟨areaIndex (0,3,5),true,(186323/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[177,
    25,
    3,
    163,
    175],⟨areaIndex (0,6,8),true,(94791/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,8),true,(94791/500000)⟩,
    ⟨areaIndex (0,3,5),true,(186323/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(263597/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(254251/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(345151/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34983/250000)⟩,
    ⟨areaIndex (0,5,8),true,(136623/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(18679/200000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 38,[32,
    38,
    154,
    44,
    34],⟨areaIndex (1,3,6),true,(18133/125000)⟩⟩,
    .regular ⟨.polynomial 39,[33,
    42,
    0,
    44,
    90],⟨areaIndex (1,6,7),true,(136799/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[34,
    35,
    156,
    44,
    36],⟨areaIndex (1,6,8),true,(83503/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    40,
    1,
    6,
    130],⟨areaIndex (1,4,7),true,(246911/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[3,
    142,
    21,
    44,
    131],⟨areaIndex (1,3,8),true,(171803/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[27,
    25,
    1,
    140,
    26],⟨areaIndex (4,5,7),true,(212923/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[157,
    43,
    49,
    9,
    133],⟨areaIndex (2,4,7),true,(91599/500000)⟩⟩,
    .regular ⟨.polynomial 56,[155,
    44,
    50,
    46,
    41],⟨areaIndex (5,6,7),true,(121959/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,6,7),true,(121959/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(91599/500000)⟩,
    ⟨areaIndex (4,5,7),true,(212923/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(171803/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(246911/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(83503/500000)⟩,
    ⟨areaIndex (1,6,7),true,(136799/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(18133/125000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.support 23 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [39,
    184] ⟨areaIndex (0,1,7),true,(10863/62500)⟩,
    .support 46 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [42,
    172] ⟨areaIndex (0,4,8),true,(144311/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[203,
    164,
    15,
    24,
    40,
    29,
    22],⟨areaIndex (2,3,6),true,(225203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[204,
    165,
    16,
    25,
    29,
    170,
    4],⟨areaIndex (2,6,7),true,(62151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[205,
    166,
    17,
    26,
    40,
    27,
    23],⟨areaIndex (2,6,8),true,(58149/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[206,
    167,
    18,
    27,
    40,
    30,
    16],⟨areaIndex (3,6,7),true,(45793/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[207,
    168,
    19,
    28,
    18,
    9,
    154],⟨areaIndex (3,6,8),true,(233887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[208,
    169,
    20,
    29,
    41,
    28,
    35],⟨areaIndex (6,7,8),true,(337069/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (6,7,8),true,(337069/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(233887/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(45793/200000)⟩,
    ⟨areaIndex (2,6,8),true,(58149/200000)⟩,
    ⟨areaIndex (2,6,7),true,(62151/500000)⟩,
    ⟨areaIndex (2,3,6),true,(225203/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(144311/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(10863/62500)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[203,
    13,
    16,
    30,
    189,
    38,
    151],⟨areaIndex (4,5,6),true,(158159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[200,
    165,
    24,
    27,
    42,
    10,
    11],⟨areaIndex (4,6,7),true,(60703/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[194,
    4,
    182,
    196,
    49,
    9],⟨areaIndex (0,1,6),true,(99401/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,4,true⟩,[195,
    5,
    183,
    197,
    21,
    44],⟨areaIndex (0,4,6),true,(141749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,5,true⟩,[196,
    6,
    184,
    198,
    21,
    44],⟨areaIndex (0,5,6),true,(9669/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,1,8,true⟩,[197,
    7,
    185,
    199,
    208,
    16,
    34],⟨areaIndex (1,6,8),false,(42539/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,4,true⟩,[198,
    8,
    186,
    200,
    206,
    34,
    15],⟨areaIndex (2,4,6),false,(296491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,4,7,false⟩,[199,
    9,
    187,
    201,
    192,
    26],⟨areaIndex (4,6,7),false,(93151/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,7),false,(93151/250000)⟩,
    ⟨areaIndex (2,4,6),false,(296491/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(42539/125000)⟩,
    ⟨areaIndex (0,5,6),true,(9669/100000)⟩,
    ⟨areaIndex (0,4,6),true,(141749/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(99401/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(60703/250000)⟩,
    ⟨areaIndex (4,5,6),true,(158159/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,7,3),6,4,8,true⟩,[200,
    10,
    188,
    202,
    14,
    164,
    44],⟨areaIndex (4,6,8),true,(27327/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[190,
    17,
    189,
    4,
    220,
    48,
    184],⟨areaIndex (1,2,6),true,(32587/250000)⟩⟩,
    .regular ⟨.polynomial 25,[204,
    7,
    25],⟨areaIndex (0,1,3),true,(67493/200000)⟩⟩,
    .regular ⟨.polynomial 26,[205,
    37,
    16],⟨areaIndex (0,2,3),true,(430359/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[8,
    38,
    44],⟨areaIndex (0,2,4),true,(403909/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[39,
    29,
    16],⟨areaIndex (0,2,8),true,(592483/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[208,
    194,
    16],⟨areaIndex (0,3,7),true,(82993/200000)⟩⟩,
    .regular ⟨.polynomial 30,[11,
    195,
    13],⟨areaIndex (0,4,7),true,(477561/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,4,7),true,(477561/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(82993/200000)⟩,
    ⟨areaIndex (0,2,8),true,(592483/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(403909/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(430359/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(67493/200000)⟩,
    ⟨areaIndex (1,2,6),true,(32587/250000)⟩,
    ⟨areaIndex (4,6,8),true,(27327/125000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 58,[196,
    32,
    16],⟨areaIndex (0,7,8),true,(619651/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[185,
    7,
    181],⟨areaIndex (1,2,5),true,(79087/250000)⟩⟩,
    .regular ⟨.polynomial 33,[186,
    188,
    17],⟨areaIndex (1,4,5),true,(344159/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[189,
    13,
    168],⟨areaIndex (1,4,8),false,(692713/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[184,
    13,
    162],⟨areaIndex (2,4,5),false,(29581/62500)⟩⟩,
    .regular ⟨.polynomial 60,[164,
    40,
    19],⟨areaIndex (3,4,6),true,(56759/250000)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    175,
    178],⟨areaIndex (4,7,8),true,(48601/125000)⟩⟩,
    .regular ⟨.polynomial 61,[165,
    15,
    31],⟨areaIndex (4,5,7),false,(10409/20000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,5,7),false,(10409/20000)⟩,
    ⟨areaIndex (4,7,8),true,(48601/125000)⟩,
    ⟨areaIndex (3,4,6),true,(56759/250000)⟩,
    ⟨areaIndex (2,4,5),false,(29581/62500)⟩,
    ⟨areaIndex (1,4,8),false,(692713/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(344159/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(79087/250000)⟩,
    ⟨areaIndex (0,7,8),true,(619651/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 3,[235,
    191,
    12,
    199,
    222],⟨areaIndex (1,2,3),true,(2783/20000)⟩⟩,
    .regular ⟨.polynomial 4,[32,
    192,
    10,
    200,
    198],⟨areaIndex (0,2,7),true,(18637/125000)⟩⟩,
    .regular ⟨.polynomial 4,[33,
    193,
    11,
    201,
    224],⟨areaIndex (1,3,7),true,(78271/500000)⟩⟩,
    .regular ⟨.polynomial 5,[238,
    51,
    13,
    202,
    225],⟨areaIndex (1,2,8),true,(49241/250000)⟩⟩,
    .regular ⟨.polynomial 51,[17,
    208,
    35,
    222,
    220],⟨areaIndex (0,1,6),true,(52133/500000)⟩⟩,
    .regular ⟨.polynomial 8,[17,
    185,
    47,
    54,
    219],⟨areaIndex (2,3,4),true,(301141/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    186,
    36,
    55,
    220],⟨areaIndex (2,4,8),true,(176469/500000)⟩⟩,
    .regular ⟨.polynomial 62,[225,
    35,
    211,
    36,
    174],⟨areaIndex (0,2,6),true,(120373/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,6),true,(120373/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(176469/500000)⟩,
    ⟨areaIndex (2,3,4),true,(301141/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(52133/500000)⟩,
    ⟨areaIndex (1,2,8),true,(49241/250000)⟩,
    ⟨areaIndex (1,3,7),true,(78271/500000)⟩,
    ⟨areaIndex (0,2,7),true,(18637/125000)⟩,
    ⟨areaIndex (1,2,3),true,(2783/20000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 11,[20,
    186,
    52,
    199,
    224],⟨areaIndex (2,3,8),true,(79077/500000)⟩⟩,
    .regular ⟨.polynomial 52,[1,
    32,
    29,
    197,
    26],⟨areaIndex (0,5,6),true,(108673/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[2,
    33,
    30,
    198,
    216],⟨areaIndex (2,4,6),true,(166413/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[22,
    186,
    224,
    4,
    14],⟨areaIndex (0,4,8),true,(37179/250000)⟩⟩,
    .regular ⟨.polynomial 37,[230,
    34,
    216,
    14,
    179],⟨areaIndex (0,4,6),true,(8091/50000)⟩⟩,
    .regular ⟨.polynomial 64,[22,
    1,
    57,
    21,
    214],⟨areaIndex (0,3,4),true,(273177/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[0,
    192,
    23,
    194,
    195],⟨areaIndex (0,3,8),true,(11313/31250)⟩⟩,
    .regular ⟨.polynomial 15,[1,
    193,
    24,
    195,
    229],⟨areaIndex (3,4,7),true,(133337/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,7),true,(133337/500000)⟩,
    ⟨areaIndex (0,3,8),true,(11313/31250)⟩,
    ⟨areaIndex (0,3,4),true,(273177/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(8091/50000)⟩,
    ⟨areaIndex (0,4,8),true,(37179/250000)⟩,
    ⟨areaIndex (2,4,6),true,(166413/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(108673/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(79077/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 17,[234,
    23,
    1,
    220,
    232],⟨areaIndex (0,6,8),true,(50049/250000)⟩⟩,
    .regular ⟨.polynomial 65,[230,
    18,
    25,
    192,
    17],⟨areaIndex (0,4,8),true,(38703/250000)⟩⟩,
    .regular ⟨.polynomial 38,[32,
    20,
    212,
    47,
    35],⟨areaIndex (1,3,6),true,(42613/250000)⟩⟩,
    .regular ⟨.polynomial 39,[33,
    45,
    0,
    47,
    148],⟨areaIndex (1,6,7),true,(30839/200000)⟩⟩,
    .regular ⟨.polynomial 40,[34,
    35,
    214,
    47,
    37],⟨areaIndex (1,6,8),true,(187309/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[18,
    43,
    1,
    5,
    188],⟨areaIndex (1,4,7),true,(58609/200000)⟩⟩,
    .regular ⟨.polynomial 55,[3,
    200,
    19,
    47,
    189],⟨areaIndex (1,3,8),true,(24287/125000)⟩⟩,
    .regular ⟨.polynomial 66,[20,
    47,
    3,
    201,
    190],⟨areaIndex (1,7,8),true,(124257/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,7,8),true,(124257/500000)⟩,
    ⟨areaIndex (1,3,8),true,(24287/125000)⟩,
    ⟨areaIndex (1,4,7),true,(58609/200000)⟩,
    ⟨areaIndex (1,6,8),true,(187309/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(30839/200000)⟩,
    ⟨areaIndex (1,3,6),true,(42613/250000)⟩,
    ⟨areaIndex (0,4,8),true,(38703/250000)⟩,
    ⟨areaIndex (0,6,8),true,(50049/250000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 20,[29,
    25,
    2,
    199,
    28],⟨areaIndex (4,5,7),true,(232513/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[216,
    47,
    53,
    9,
    192],⟨areaIndex (2,4,7),true,(41277/200000)⟩⟩,
    .regular ⟨.polynomial 56,[214,
    48,
    54,
    49,
    43],⟨areaIndex (5,6,7),true,(142469/1000000)⟩⟩,
    .support 23 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [40,
    243] ⟨areaIndex (0,1,7),true,(23379/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,3,false⟩,[261,
    222,
    15,
    23,
    40,
    27,
    22],⟨areaIndex (2,3,6),true,(242251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[262,
    223,
    16,
    24,
    27,
    228,
    3],⟨areaIndex (2,6,7),true,(132951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[263,
    224,
    17,
    25,
    40,
    26,
    23],⟨areaIndex (2,6,8),true,(321339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[264,
    225,
    18,
    26,
    40,
    28,
    15],⟨areaIndex (3,6,7),true,(29977/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,6,7),true,(29977/125000)⟩,
    ⟨areaIndex (2,6,8),true,(321339/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(132951/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(242251/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(23379/125000)⟩,
    ⟨areaIndex (5,6,7),true,(142469/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(41277/200000)⟩,
    ⟨areaIndex (4,5,7),true,(232513/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[265,
    226,
    19,
    27,
    17,
    9,
    212],⟨areaIndex (3,6,8),true,(10063/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[266,
    227,
    20,
    28,
    40,
    9,
    34],⟨areaIndex (6,7,8),true,(363739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,4,5,false⟩,[261,
    13,
    17,
    29,
    247,
    39,
    209],⟨areaIndex (4,5,6),true,(40921/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[258,
    223,
    25,
    27,
    43,
    9,
    10],⟨areaIndex (4,6,7),true,(135189/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[252,
    4,
    240,
    254,
    49,
    8],⟨areaIndex (0,1,6),true,(106963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,1,8,true⟩,[253,
    5,
    241,
    255,
    264,
    14,
    13],⟨areaIndex (1,6,8),false,(66181/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,4,true⟩,[254,
    6,
    242,
    256,
    262,
    32,
    12],⟨areaIndex (2,4,6),false,(7167/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,4,8,true⟩,[255,
    7,
    243,
    257,
    21,
    219,
    40],⟨areaIndex (4,6,8),true,(113929/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,8),true,(113929/500000)⟩,
    ⟨areaIndex (2,4,6),false,(7167/25000)⟩,
    ⟨areaIndex (1,6,8),false,(66181/200000)⟩,
    ⟨areaIndex (0,1,6),true,(106963/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(135189/500000)⟩,
    ⟨areaIndex (4,5,6),true,(40921/250000)⟩,
    ⟨areaIndex (6,7,8),true,(363739/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(10063/40000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[245,
    13,
    244,
    30,
    275,
    46,
    239],⟨areaIndex (1,2,6),true,(163/1250)⟩⟩,
    .regular ⟨.polynomial 25,[259,
    4,
    22],⟨areaIndex (0,1,3),true,(74083/200000)⟩⟩,
    .regular ⟨.polynomial 67,[267,
    51,
    232],⟨areaIndex (0,2,7),false,(171991/500000)⟩⟩,
    .regular ⟨.polynomial 57,[30,
    35,
    32],⟨areaIndex (0,2,4),true,(224303/500000)⟩⟩,
    .regular ⟨.polynomial 27,[36,
    27,
    13],⟨areaIndex (0,2,8),true,(160477/250000)⟩⟩,
    .regular ⟨.polynomial 28,[263,
    249,
    13],⟨areaIndex (0,3,7),true,(53227/125000)⟩⟩,
    .regular ⟨.polynomial 30,[33,
    250,
    10],⟨areaIndex (0,4,7),true,(262599/500000)⟩⟩,
    .regular ⟨.polynomial 31,[239,
    6,
    235],⟨areaIndex (1,2,5),true,(791/2500)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,2,5),true,(791/2500)⟩,
    ⟨areaIndex (0,4,7),true,(262599/500000)⟩,
    ⟨areaIndex (0,3,7),true,(53227/125000)⟩,
    ⟨areaIndex (0,2,8),true,(160477/250000)⟩,
    ⟨areaIndex (0,2,4),true,(224303/500000)⟩,
    ⟨areaIndex (0,2,7),false,(171991/500000)⟩,
    ⟨areaIndex (0,1,3),true,(74083/200000)⟩,
    ⟨areaIndex (1,2,6),true,(163/1250)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 33,[240,
    242,
    13],⟨areaIndex (1,4,5),true,(87421/250000)⟩⟩,
    .regular ⟨.polynomial 49,[243,
    11,
    222],⟨areaIndex (1,4,8),false,(341653/500000)⟩⟩,
    .regular ⟨.polynomial 59,[238,
    11,
    216],⟨areaIndex (2,4,5),false,(92697/200000)⟩⟩,
    .regular ⟨.polynomial 60,[218,
    35,
    15],⟨areaIndex (3,4,6),true,(10681/40000)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    229,
    232],⟨areaIndex (4,7,8),true,(401231/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[25,
    244,
    7,
    252,
    250],⟨areaIndex (0,2,7),true,(155193/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[26,
    245,
    8,
    253,
    11],⟨areaIndex (1,3,7),true,(165691/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[13,
    259,
    27,
    273,
    271],⟨areaIndex (0,1,6),true,(113683/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,1,6),true,(113683/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(165691/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(155193/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(401231/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(10681/40000)⟩,
    ⟨areaIndex (2,4,5),false,(92697/200000)⟩,
    ⟨areaIndex (1,4,8),false,(341653/500000)⟩,
    ⟨areaIndex (1,4,5),true,(87421/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 9,[11,
    236,
    38,
    47,
    270],⟨areaIndex (2,4,8),true,(384533/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[275,
    27,
    261,
    28,
    224],⟨areaIndex (0,2,6),true,(129223/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[0,
    23,
    45,
    246,
    19],⟨areaIndex (0,5,6),true,(31569/250000)⟩⟩,
    .regular ⟨.polynomial 63,[15,
    234,
    272,
    2,
    8],⟨areaIndex (0,4,8),true,(41793/250000)⟩⟩,
    .regular ⟨.polynomial 37,[278,
    24,
    264,
    8,
    227],⟨areaIndex (0,4,6),true,(92543/500000)⟩⟩,
    .regular ⟨.polynomial 64,[15,
    1,
    46,
    14,
    262],⟨areaIndex (0,3,4),true,(315107/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[0,
    240,
    16,
    242,
    243],⟨areaIndex (0,3,8),true,(189889/500000)⟩⟩,
    .regular ⟨.polynomial 15,[1,
    241,
    17,
    243,
    277],⟨areaIndex (3,4,7),true,(279759/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,4,7),true,(279759/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(189889/500000)⟩,
    ⟨areaIndex (0,3,4),true,(315107/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(92543/500000)⟩,
    ⟨areaIndex (0,4,8),true,(41793/250000)⟩,
    ⟨areaIndex (0,5,6),true,(31569/250000)⟩,
    ⟨areaIndex (0,2,6),true,(129223/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(384533/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 68,[282,
    30,
    268,
    31,
    231],⟨areaIndex (0,6,8),true,(2649/12500)⟩⟩,
    .regular ⟨.polynomial 38,[24,
    13,
    259,
    36,
    26],⟨areaIndex (1,3,6),true,(100023/500000)⟩⟩,
    .regular ⟨.polynomial 39,[25,
    34,
    0,
    36,
    195],⟨areaIndex (1,6,7),true,(174849/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[26,
    27,
    261,
    36,
    28],⟨areaIndex (1,6,8),true,(207887/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[13,
    32,
    1,
    4,
    235],⟨areaIndex (1,4,7),true,(347057/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[3,
    247,
    14,
    36,
    236],⟨areaIndex (1,3,8),true,(111633/500000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    17,
    1,
    245,
    20],⟨areaIndex (4,5,7),true,(126283/500000)⟩⟩,
    .regular ⟨.polynomial 69,[42,
    7,
    262,
    19,
    238],⟨areaIndex (2,3,4),true,(85737/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,4),true,(85737/250000)⟩,
    ⟨areaIndex (4,5,7),true,(126283/500000)⟩,
    ⟨areaIndex (1,3,8),true,(111633/500000)⟩,
    ⟨areaIndex (1,4,7),true,(347057/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(207887/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(174849/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(100023/500000)⟩,
    ⟨areaIndex (0,6,8),true,(2649/12500)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 21,[263,
    36,
    42,
    8,
    239],⟨areaIndex (2,4,7),true,(230863/1000000)⟩⟩,
    .regular ⟨.polynomial 70,[44,
    251,
    264,
    40,
    240],⟨areaIndex (2,3,8),true,(85039/500000)⟩⟩,
    .regular ⟨.polynomial 71,[265,
    40,
    44,
    252,
    241],⟨areaIndex (2,7,8),true,(34213/200000)⟩⟩,
    .regular ⟨.polynomial 56,[263,
    39,
    45,
    40,
    36],⟨areaIndex (5,6,7),true,(163621/1000000)⟩⟩,
    .support 23 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [34,
    292] ⟨areaIndex (0,1,7),true,(205293/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,0,1,true⟩,[310,
    271,
    16,
    21,
    310],⟨areaIndex (0,1,6),false,(148413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,0,5,false⟩,[311,
    272,
    17,
    22,
    310,
    290],⟨areaIndex (0,5,6),false,(189319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,7,false⟩,[312,
    273,
    18,
    23,
    25,
    278,
    6],⟨areaIndex (2,6,7),true,(35827/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,6,7),true,(35827/250000)⟩,
    ⟨areaIndex (0,5,6),false,(189319/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(148413/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(205293/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(163621/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(34213/200000)⟩,
    ⟨areaIndex (2,3,8),true,(85039/500000)⟩,
    ⟨areaIndex (2,4,7),true,(230863/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,7,true⟩,[313,
    274,
    19,
    24,
    34,
    25,
    16],⟨areaIndex (3,6,7),true,(252817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[314,
    275,
    20,
    25,
    18,
    11,
    261],⟨areaIndex (3,6,8),true,(1089/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[305,
    270,
    23,
    24,
    35,
    9,
    11],⟨areaIndex (4,6,7),true,(298947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[299,
    2,
    287,
    301,
    41,
    6],⟨areaIndex (0,1,6),true,(117407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,4,true⟩,[300,
    3,
    288,
    302,
    308,
    12,
    11],⟨areaIndex (2,4,6),false,(136581/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,2,8,true⟩,[301,
    4,
    289,
    303,
    305,
    11,
    10],⟨areaIndex (2,6,8),false,(454633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[291,
    10,
    290,
    27,
    321,
    38,
    285],⟨areaIndex (1,2,6),true,(16301/125000)⟩⟩,
    .regular ⟨.polynomial 72,[320,
    3,
    281],⟨areaIndex (0,4,6),false,(54023/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,6),false,(54023/250000)⟩,
    ⟨areaIndex (1,2,6),true,(16301/125000)⟩,
    ⟨areaIndex (2,6,8),false,(454633/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(136581/500000)⟩,
    ⟨areaIndex (0,1,6),true,(117407/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(298947/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(1089/4000)⟩,
    ⟨areaIndex (3,6,7),true,(252817/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 60,[255,
    24,
    5],⟨areaIndex (3,4,6),true,(308679/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[0,
    215,
    269],⟨areaIndex (4,6,8),true,(122371/500000)⟩⟩,
    .regular ⟨.polynomial 50,[32,
    284,
    29,
    3,
    5],⟨areaIndex (0,1,6),true,(26471/200000)⟩⟩,
    .regular ⟨.polynomial 50,[33,
    285,
    30,
    4,
    13],⟨areaIndex (2,4,6),true,(121803/500000)⟩⟩,
    .regular ⟨.polynomial 50,[14,
    7,
    34,
    286,
    31],⟨areaIndex (1,2,6),false,(38527/250000)⟩⟩,
    .regular ⟨.polynomial 74,[2,
    281,
    35,
    285,
    0],⟨areaIndex (0,5,6),true,(31571/200000)⟩⟩,
    .regular ⟨.polynomial 75,[36,
    26,
    29,
    7,
    16],⟨areaIndex (2,6,8),true,(367217/1000000)⟩⟩,
    .regular ⟨.polynomial 76,[34,
    287,
    1,
    289,
    17],⟨areaIndex (4,5,6),true,(214897/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,5,6),true,(214897/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(367217/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(31571/200000)⟩,
    ⟨areaIndex (1,2,6),false,(38527/250000)⟩,
    ⟨areaIndex (2,4,6),true,(121803/500000)⟩,
    ⟨areaIndex (0,1,6),true,(26471/200000)⟩,
    ⟨areaIndex (4,6,8),true,(122371/500000)⟩,
    ⟨areaIndex (3,4,6),true,(308679/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 77,[38,
    7,
    314,
    4,
    225],⟨areaIndex (0,4,6),true,(11811/62500)⟩⟩,
    .regular ⟨.polynomial 77,[39,
    8,
    315,
    5,
    9],⟨areaIndex (2,3,6),true,(289431/1000000)⟩⟩,
    .regular ⟨.polynomial 77,[10,
    227,
    316,
    6,
    9],⟨areaIndex (0,2,6),false,(158297/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[317,
    19,
    303,
    1,
    266],⟨areaIndex (0,2,6),true,(149039/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1,
    267,
    318,
    20,
    304],⟨areaIndex (2,3,6),false,(31631/100000)⟩⟩,
    .regular ⟨.polynomial 78,[1,
    19,
    319,
    6,
    0],⟨areaIndex (0,6,8),true,(118123/500000)⟩⟩,
    .regular ⟨.polynomial 52,[2,
    6,
    5,
    290,
    23],⟨areaIndex (2,4,6),true,(131003/500000)⟩⟩,
    .regular ⟨.polynomial 52,[24,
    18,
    3,
    7,
    291],⟨areaIndex (0,4,6),false,(105843/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,6),false,(105843/500000)⟩,
    ⟨areaIndex (2,4,6),true,(131003/500000)⟩,
    ⟨areaIndex (0,6,8),true,(118123/500000)⟩,
    ⟨areaIndex (2,3,6),false,(31631/100000)⟩,
    ⟨areaIndex (0,2,6),true,(149039/1000000)⟩,
    ⟨areaIndex (0,2,6),false,(158297/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(289431/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(11811/62500)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 79,[4,
    14,
    2,
    1,
    18],⟨areaIndex (0,4,6),true,(216381/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,6),true,(216381/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def bounds : List Endpoint := state34

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage122Coordinates.final_holds S ht hg
  have hs := Context46.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed67 S ht hg hbox hs,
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
      clause38_holds S hs,
      clause39_holds S hs,
      clause40_holds S hs,
      clause41_holds S hs,
      clause42_holds S hs,
      clause43_holds S hs,
      clause44_holds S hs,
      clause45_holds S hs,
      clause46_holds S hs,
      clause47_holds S hs,
      clause48_holds S hs,
      clause49_holds S hs,
      clause50_holds S hs,
      clause51_holds S hs,
      clause52_holds S hs,
      clause53_holds S hs,
      clause54_holds S hs,
      clause55_holds S hs,
      clause56_holds S hs,
      clause57_holds S hs,
      clause58_holds S hs,
      clause59_holds S hs,
      clause60_holds S hs,
      clause61_holds S hs,
      clause62_holds S hs,
      clause63_holds S hs,
      clause64_holds S hs,
      clause65_holds S hs,
      clause66_holds S hs,
      clause67_holds S hs,
      clause68_holds S hs,
      clause69_holds S hs,
      clause70_holds S hs,
      clause71_holds S hs,
      clause72_holds S hs,
      clause73_holds S hs,
      clause74_holds S hs,
      clause75_holds S hs,
      clause76_holds S hs,
      clause77_holds S hs,
      clause78_holds S hs,
      clause79_holds S hs,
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
  exact h35

theorem bound1396 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given) :
    (⟨areaIndex (0,4,6),false,(105843/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1409 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given) :
    (⟨areaIndex (0,4,6),true,(216381/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context46.given) : False :=
  false_of_endpoints (replay_holds S ht hg) (l := 0) (u := 1)
    (index := areaIndex (0,4,6)) (low := (216381/1000000)) (high := (105843/500000))
    (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Areas
