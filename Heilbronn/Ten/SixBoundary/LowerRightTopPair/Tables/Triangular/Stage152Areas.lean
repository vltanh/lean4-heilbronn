module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage151Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage152Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 152 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage152Areas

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
local notation "facts" => Context54.facts

theorem previous151 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(117758307/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (117758307/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(396208501949/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (396208501949/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(362234145297/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (362234145297/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(1796/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound389 S ht (previous151 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound24 S ht (previous151 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(922861284013/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (922861284013/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(65439/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound289 S ht (previous151 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(172920313979/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (172920313979/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(174791/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound567 S ht (previous151 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(41061/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound573 S ht (previous151 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(142703/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound408 S ht (previous151 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(3989390537/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (3989390537/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(29917/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound566 S ht (previous151 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(406187/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound508 S ht (previous151 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(67779/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound365 S ht (previous151 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(526151/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound422 S ht (previous151 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(30579/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound354 S ht (previous151 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(305937/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound497 S ht (previous151 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(32193/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound498 S ht (previous151 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(383139/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound556 S ht (previous151 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(5753/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound516 S ht (previous151 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(321879/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound557 S ht (previous151 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(448651/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (448651/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223241/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223241/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(48187/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound559 S ht (previous151 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(38279/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound564 S ht (previous151 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(15373/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound462 S ht (previous151 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(151079/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound535 S ht (previous151 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,7),true,(6947/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound531 S ht (previous151 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(10301/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound561 S ht (previous151 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound158 S ht (previous151 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(30863/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound412 S ht (previous151 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(16569/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound427 S ht (previous151 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(13323/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound436 S ht (previous151 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound164 S ht (previous151 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(7487/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound243 S ht (previous151 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(6359912849/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (6359912849/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(41151/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound533 S ht (previous151 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(51821/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound528 S ht (previous151 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(28239/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound249 S ht (previous151 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(11387/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound499 S ht (previous151 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(135879/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound548 S ht (previous151 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(142913/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound196 S ht (previous151 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93043/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound200 S ht (previous151 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(11639/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound468 S ht (previous151 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(142819/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound536 S ht (previous151 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(4591/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound576 S ht (previous151 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(97337317579/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (97337317579/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(136757/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound403 S ht (previous151 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(6733/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound383 S ht (previous151 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(768601/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound253 S ht (previous151 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(218501/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound562 S ht (previous151 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),false,(93559/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound541 S ht (previous151 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(252887/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound413 S ht (previous151 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage152Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(41791/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage151Areas.bound472 S ht (previous151 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(41791/250000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(252887/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),false,(93559/200000)⟩,
    ⟨areaIndex (5,7,8),true,(218501/500000)⟩,
    ⟨areaIndex (5,6,8),false,(768601/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(6733/20000)⟩,
    ⟨areaIndex (5,6,7),true,(136757/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(97337317579/125000000000)⟩,
    ⟨areaIndex (4,6,8),true,(4591/15625)⟩,
    ⟨areaIndex (4,6,7),true,(142819/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(11639/125000)⟩,
    ⟨areaIndex (4,5,6),true,(93043/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(142913/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(135879/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(11387/62500)⟩,
    ⟨areaIndex (3,6,7),true,(28239/200000)⟩,
    ⟨areaIndex (3,5,7),true,(51821/250000)⟩,
    ⟨areaIndex (3,5,6),true,(41151/250000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(6359912849/12500000000)⟩,
    ⟨areaIndex (2,8,9),true,(7487/50000)⟩,
    ⟨areaIndex (2,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(13323/125000)⟩,
    ⟨areaIndex (2,6,8),false,(16569/40000)⟩,
    ⟨areaIndex (2,6,8),true,(30863/200000)⟩,
    ⟨areaIndex (2,6,7),true,(98411/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(10301/25000)⟩,
    ⟨areaIndex (2,5,7),true,(6947/50000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(151079/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(15373/125000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(38279/200000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(48187/125000)⟩,
    ⟨areaIndex (1,4,8),false,(223241/250000)⟩,
    ⟨areaIndex (1,4,6),false,(448651/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(321879/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(5753/15625)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(383139/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32193/250000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(305937/500000)⟩,
    ⟨areaIndex (0,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(30579/200000)⟩,
    ⟨areaIndex (0,6,8),false,(526151/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(67779/200000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(406187/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29917/250000)⟩,
    ⟨areaIndex (0,4,8),false,(3989390537/5000000000)⟩,
    ⟨areaIndex (0,4,8),true,(142703/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(41061/100000)⟩,
    ⟨areaIndex (0,4,6),true,(174791/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(172920313979/250000000000)⟩,
    ⟨areaIndex (0,3,7),true,(65439/200000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(922861284013/1000000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,7),true,(105639/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(1796/15625)⟩,
    ⟨areaIndex (0,2,5),false,(362234145297/500000000000)⟩,
    ⟨areaIndex (0,2,4),false,(396208501949/500000000000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(117758307/200000000)⟩]

def terms0 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause0 : Clause := [(terms0.index facts).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation1 : Relation := .affine (0,3,8,9)
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,6,8,9)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,5,8,9)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (5,6,8,9)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (5,7,8,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .fan (0,7,8) 6
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨7,2,5,6,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,2,4,6)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,2,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,3,6,7)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,4,6,7)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,5,6,7)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (1,3,5,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,6,7,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (4,7,8,9)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨6,2,3,7,9⟩
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,2,3,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,7,8,9)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨9,0,1,7,8⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (0,1,8,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (2,4,8,9)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨7,0,3,4,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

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
    clause35]

def steps0 : List Step := [.support 0 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [49,
    79] ⟨areaIndex (0,3,9),true,(6831/50000)⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[60,
    2,
    55,
    59,
    72,
    70],⟨areaIndex (0,3,9),false,(430727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,1,4,false⟩,[61,
    3,
    56,
    60,
    80,
    49,
    48],⟨areaIndex (1,4,9),false,(128031/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[28,
    12,
    19,
    27,
    74,
    70,
    63],⟨areaIndex (0,6,9),true,(2389/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[29,
    13,
    20,
    28,
    74,
    70,
    61],⟨areaIndex (0,7,9),true,(204639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[30,
    14,
    21,
    29,
    57,
    53,
    50],⟨areaIndex (1,5,9),true,(199497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[31,
    15,
    22,
    30,
    46,
    42,
    38],⟨areaIndex (2,5,9),true,(169301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[32,
    16,
    23,
    31,
    30,
    22,
    14],⟨areaIndex (5,6,9),true,(150651/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,6,9),true,(150651/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(169301/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199497/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(204639/500000)⟩,
    ⟨areaIndex (0,6,9),true,(2389/15625)⟩,
    ⟨areaIndex (1,4,9),false,(128031/200000)⟩,
    ⟨areaIndex (0,3,9),false,(430727/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(6831/50000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[33,
    17,
    24,
    32,
    30,
    22,
    13],⟨areaIndex (5,7,9),true,(176839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[15,
    10,
    12,
    1,
    42,
    40,
    36],⟨areaIndex (2,7,9),true,(27509/250000)⟩⟩,
    .regular ⟨.polynomial 1,[64,
    9,
    26],⟨areaIndex (0,3,8),true,(16131/50000)⟩⟩,
    .regular ⟨.polynomial 2,[65,
    7,
    12],⟨areaIndex (0,6,8),true,(21181/62500)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    6,
    15],⟨areaIndex (1,5,8),true,(385497/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[16,
    5,
    14],⟨areaIndex (5,6,8),true,(336651/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    5,
    14],⟨areaIndex (5,7,8),true,(437003/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[71,
    76,
    3],⟨areaIndex (6,7,8),false,(220071/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (6,7,8),false,(220071/500000)⟩,
    ⟨areaIndex (5,7,8),true,(437003/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336651/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(385497/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(21181/62500)⟩,
    ⟨areaIndex (0,3,8),true,(16131/50000)⟩,
    ⟨areaIndex (2,7,9),true,(27509/250000)⟩,
    ⟨areaIndex (5,7,9),true,(176839/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 7,[79,
    33,
    11,
    40,
    14],⟨areaIndex (4,7,9),true,(64037/500000)⟩⟩,
    .regular ⟨.polynomial 8,[87,
    2,
    79,
    35,
    73],⟨areaIndex (3,5,7),true,(41457/200000)⟩⟩,
    .regular ⟨.polynomial 9,[84,
    6,
    83,
    79,
    74],⟨areaIndex (0,4,6),true,(21849/125000)⟩⟩,
    .regular ⟨.polynomial 10,[80,
    5,
    7,
    27,
    3],⟨areaIndex (0,5,6),true,(176431/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[73,
    6,
    63,
    54,
    49],⟨areaIndex (1,5,6),true,(3923/31250)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    23,
    52,
    7,
    50],⟨areaIndex (5,6,7),true,(68379/500000)⟩⟩,
    .regular ⟨.polynomial 13,[53,
    7,
    49,
    0,
    6],⟨areaIndex (2,5,7),true,(138941/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[44,
    9,
    43,
    1,
    7],⟨areaIndex (3,5,6),true,(32921/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,6),true,(32921/200000)⟩,
    ⟨areaIndex (2,5,7),true,(138941/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(68379/500000)⟩,
    ⟨areaIndex (1,5,6),true,(3923/31250)⟩,
    ⟨areaIndex (0,5,6),true,(176431/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21849/125000)⟩,
    ⟨areaIndex (3,5,7),true,(41457/200000)⟩,
    ⟨areaIndex (4,7,9),true,(64037/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[100,
    58,
    4,
    99,
    94,
    63,
    6],⟨areaIndex (3,6,7),true,(35299/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[84,
    26,
    79,
    21,
    95,
    0,
    43],⟨areaIndex (3,7,9),true,(71457/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[85,
    27,
    80,
    22,
    87,
    10],⟨areaIndex (6,7,9),false,(268109/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[83,
    29,
    15,
    88,
    99,
    54],⟨areaIndex (2,6,8),false,(414223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[53,
    37,
    44,
    52,
    3,
    40,
    30],⟨areaIndex (6,7,9),true,(40477/250000)⟩⟩,
    .regular ⟨.polynomial 15,[10,
    104,
    64],⟨areaIndex (0,2,4),true,(23921/62500)⟩⟩,
    .regular ⟨.polynomial 16,[10,
    105,
    64],⟨areaIndex (0,2,5),true,(123/320)⟩⟩,
    .regular ⟨.polynomial 17,[102,
    92,
    6],⟨areaIndex (0,3,7),true,(81799/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,7),true,(81799/250000)⟩,
    ⟨areaIndex (0,2,5),true,(123/320)⟩,
    ⟨areaIndex (0,2,4),true,(23921/62500)⟩,
    ⟨areaIndex (6,7,9),true,(40477/250000)⟩,
    ⟨areaIndex (2,6,8),false,(414223/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(268109/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(71457/500000)⟩,
    ⟨areaIndex (3,6,7),true,(35299/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 18,[13,
    93,
    44],⟨areaIndex (0,4,7),true,(410611/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[13,
    94,
    11],⟨areaIndex (0,5,7),true,(406189/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[13,
    85,
    10],⟨areaIndex (1,3,5),true,(383141/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[79,
    77,
    6],⟨areaIndex (1,7,9),true,(86977/250000)⟩⟩,
    .regular ⟨.polynomial 22,[45,
    19,
    36],⟨areaIndex (4,7,8),true,(194119/500000)⟩⟩,
    .regular ⟨.polynomial 23,[6,
    102,
    110,
    105,
    114],⟨areaIndex (0,5,8),true,(30107/200000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    0,
    27,
    4,
    94],⟨areaIndex (0,3,5),true,(51689/250000)⟩⟩,
    .regular ⟨.polynomial 25,[107,
    2,
    6,
    52,
    103],⟨areaIndex (4,5,7),true,(93113/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,7),true,(93113/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(51689/250000)⟩,
    ⟨areaIndex (0,5,8),true,(30107/200000)⟩,
    ⟨areaIndex (4,7,8),true,(194119/500000)⟩,
    ⟨areaIndex (1,7,9),true,(86977/250000)⟩,
    ⟨areaIndex (1,3,5),true,(383141/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406189/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410611/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 10,[101,
    26,
    28,
    18,
    24],⟨areaIndex (0,5,6),true,(11027/62500)⟩⟩,
    .regular ⟨.polynomial 26,[72,
    60,
    69,
    16,
    14],⟨areaIndex (2,3,6),true,(53003/500000)⟩⟩,
    .regular ⟨.polynomial 27,[73,
    5,
    69,
    54,
    26],⟨areaIndex (2,4,7),true,(25973/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[119,
    77,
    2,
    118,
    10,
    0,
    3],⟨areaIndex (4,6,7),true,(7141/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[100,
    44,
    98,
    39,
    112,
    4,
    57],⟨areaIndex (4,5,9),true,(23253/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[70,
    54,
    61,
    69,
    13,
    12,
    102],⟨areaIndex (0,7,9),true,(409279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[71,
    55,
    62,
    70,
    28,
    6,
    31],⟨areaIndex (5,7,9),true,(4421/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[57,
    47,
    56,
    30,
    115,
    13,
    9],⟨areaIndex (0,5,9),true,(139867/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,9),true,(139867/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(4421/25000)⟩,
    ⟨areaIndex (0,7,9),true,(409279/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(23253/250000)⟩,
    ⟨areaIndex (4,6,7),true,(7141/50000)⟩,
    ⟨areaIndex (2,4,7),true,(25973/200000)⟩,
    ⟨areaIndex (2,3,6),true,(53003/500000)⟩,
    ⟨areaIndex (0,5,6),true,(11027/62500)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 28,[119,
    123,
    6],⟨areaIndex (0,2,3),true,(6279/20000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    124,
    83],⟨areaIndex (0,2,5),true,(48047/125000)⟩⟩,
    .regular ⟨.polynomial 18,[31,
    111,
    6],⟨areaIndex (0,4,7),true,(102653/250000)⟩⟩,
    .regular ⟨.polynomial 19,[10,
    112,
    29],⟨areaIndex (0,5,7),true,(40619/100000)⟩⟩,
    .regular ⟨.polynomial 29,[108,
    106,
    6],⟨areaIndex (7,8,9),false,(369759/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[56,
    6,
    53],⟨areaIndex (5,7,8),true,(109251/250000)⟩⟩,
    .regular ⟨.polynomial 30,[8,
    95,
    108,
    18,
    1],⟨areaIndex (0,1,9),true,(47611/250000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    1,
    3,
    73,
    111],⟨areaIndex (3,5,7),true,(103643/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,7),true,(103643/500000)⟩,
    ⟨areaIndex (0,1,9),true,(47611/250000)⟩,
    ⟨areaIndex (5,7,8),true,(109251/250000)⟩,
    ⟨areaIndex (7,8,9),false,(369759/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(40619/100000)⟩,
    ⟨areaIndex (0,4,7),true,(102653/250000)⟩,
    ⟨areaIndex (0,2,5),true,(48047/125000)⟩,
    ⟨areaIndex (0,2,3),true,(6279/20000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 31,[8,
    39,
    10,
    11,
    60],⟨areaIndex (0,4,9),true,(11967/100000)⟩⟩,
    .regular ⟨.polynomial 9,[6,
    45,
    122,
    118,
    113],⟨areaIndex (0,4,6),true,(174793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[83,
    67,
    74,
    82,
    9,
    28,
    131],⟨areaIndex (0,2,9),true,(19789/50000)⟩⟩,
    .regular ⟨.polynomial 32,[113,
    4,
    100],⟨areaIndex (0,1,8),true,(94111/250000)⟩⟩,
    .regular ⟨.polynomial 15,[2,
    135,
    95],⟨areaIndex (0,2,4),true,(382737/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[3,
    122,
    17],⟨areaIndex (0,4,7),true,(410613/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[3,
    86,
    5,
    99,
    60],⟨areaIndex (2,4,9),true,(127429/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    37,
    17,
    87,
    61],⟨areaIndex (4,7,9),true,(5123/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,7,9),true,(5123/40000)⟩,
    ⟨areaIndex (2,4,9),true,(127429/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410613/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(382737/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(94111/250000)⟩,
    ⟨areaIndex (0,2,9),true,(19789/50000)⟩,
    ⟨areaIndex (0,4,6),true,(174793/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(11967/100000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 34,[90,
    1,
    73],⟨areaIndex (2,4,8),true,(370169/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[74,
    1,
    65],⟨areaIndex (4,7,8),true,(388239/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[34,
    0,
    4,
    84,
    122],⟨areaIndex (3,4,7),true,(189461/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7),true,(189461/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388239/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(370169/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def bounds : List Endpoint := state8

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage152Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed79 S ht hg hbox hs,
      seed78 S ht hg hbox hs,
      seed77 S ht hg hbox hs,
      seed76 S ht hg hbox hs,
      seed75 S ht hg hbox hs,
      seed74 S ht hg hbox hs,
      seed73 S ht hg hbox hs,
      seed72 S ht hg hbox hs,
      seed71 S ht hg hbox hs,
      seed70 S ht hg hbox hs,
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
      clause34_holds S hs,
      clause35_holds S hs,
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

theorem bound22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(1796/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),false,(526151/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),false,(305937/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,6),true,(32193/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(5753/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(321879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound136 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(15373/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound138 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,9),true,(151079/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),true,(30863/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(11387/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound192 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,9),true,(135879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(4591/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),false,(768601/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(41791/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound249 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),false,(128031/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound265 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(2389/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound268 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,9),true,(169301/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound271 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,9),true,(27509/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound272 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(16131/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound273 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(21181/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound276 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(385497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound279 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(336651/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound293 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(68379/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound294 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,7),true,(138941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound295 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),true,(32921/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound299 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(35299/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound302 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,7,9),true,(71457/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound308 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),false,(414223/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound318 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(81799/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound322 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(383141/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound325 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,7,9),true,(86977/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound329 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,8),true,(30107/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound332 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,5),true,(51689/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound333 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,7),true,(93113/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound334 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,6),true,(11027/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound336 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,6),true,(53003/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound337 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,7),true,(25973/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound341 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(7141/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound344 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,9),true,(23253/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound346 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),true,(409279/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound347 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),true,(4421/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound348 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,9),true,(139867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound349 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(6279/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(48047/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound356 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(109251/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound357 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,1,9),true,(47611/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,7),true,(103643/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound360 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(11967/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound361 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(174793/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound368 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,9),true,(19789/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound369 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,1,8),true,(94111/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound370 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,4),true,(382737/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound371 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(410613/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound374 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,9),true,(127429/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(5123/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,8),true,(370169/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound378 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(388239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound379 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,4,7),true,(189461/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage152Areas
