module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 148 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Areas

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

theorem previous147 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(11783267/20000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (11783267/20000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(1569/5000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1552 S ht (previous147 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(19811252633/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (19811252633/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(191987/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1907 S ht (previous147 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(181136267829/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (181136267829/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(22983/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1488 S ht (previous147 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(230739193467/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (230739193467/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(327123/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1555 S ht (previous147 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(279801/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (279801/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(64433/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1725 S ht (previous147 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(345962320237/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (345962320237/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(205021/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1896 S ht (previous147 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(142583/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1823 S ht (previous147 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(997360527/1250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (997360527/1250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(119397/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1814 S ht (previous147 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(101397/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1908 S ht (previous147 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(338693/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1841 S ht (previous147 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(152693/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1834 S ht (previous147 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21801/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21801/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(51123/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1894 S ht (previous147 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(181136397223/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (181136397223/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(726787/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (726787/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(32827/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1564 S ht (previous147 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(76519/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1846 S ht (previous147 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(46013/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1467 S ht (previous147 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(341276707949/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (341276707949/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(160893/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1801 S ht (previous147 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(56021/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1818 S ht (previous147 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(55811/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (55811/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(159591/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1820 S ht (previous147 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(125321/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1819 S ht (previous147 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(192573/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1850 S ht (previous147 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(199498113/781250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (199498113/781250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(122911/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1380 S ht (previous147 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(411731/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1807 S ht (previous147 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound327 S ht (previous147 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(26539/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound249 S ht (previous147 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(31815562849/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (31815562849/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(570059/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (570059/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(141123/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1513 S ht (previous147 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(22763/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1440 S ht (previous147 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(142581/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1863 S ht (previous147 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(146827/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1808 S ht (previous147 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(15513/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1851 S ht (previous147 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(1216735611/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (1216735611/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(63863/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1812 S ht (previous147 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(136529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1887 S ht (previous147 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(336419/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1663 S ht (previous147 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(436599/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1664 S ht (previous147 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21801/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21801/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(126381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1692 S ht (previous147 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(161759/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage147Areas.bound1877 S ht (previous147 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage148Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(161759/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(126381/500000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),false,(21801/25000)⟩,
    ⟨areaIndex (5,7,8),true,(436599/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336419/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136529/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(63863/500000)⟩,
    ⟨areaIndex (4,7,8),false,(1216735611/1562500000)⟩,
    ⟨areaIndex (4,7,8),true,(15513/40000)⟩,
    ⟨areaIndex (4,6,8),true,(146827/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142581/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(22763/125000)⟩,
    ⟨areaIndex (3,6,7),true,(141123/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(570059/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(31815562849/62500000000)⟩,
    ⟨areaIndex (2,7,8),true,(26539/200000)⟩,
    ⟨areaIndex (2,6,7),true,(98403/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411731/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(122911/1000000)⟩,
    ⟨areaIndex (2,3,7),false,(199498113/781250000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(192573/500000)⟩,
    ⟨areaIndex (1,5,6),true,(125321/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(159591/1000000)⟩,
    ⟨areaIndex (1,4,7),false,(55811/62500)⟩,
    ⟨areaIndex (1,4,6),true,(56021/500000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(160893/500000)⟩,
    ⟨areaIndex (1,3,8),false,(341276707949/500000000000)⟩,
    ⟨areaIndex (1,3,8),true,(46013/125000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(76519/200000)⟩,
    ⟨areaIndex (1,2,9),true,(32827/100000)⟩,
    ⟨areaIndex (1,2,8),false,(726787/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(181136397223/250000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(51123/125000)⟩,
    ⟨areaIndex (0,7,8),false,(21801/25000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(152693/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338693/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(101397/250000)⟩,
    ⟨areaIndex (0,4,9),true,(119397/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(997360527/1250000000)⟩,
    ⟨areaIndex (0,4,8),true,(142583/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205021/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(345962320237/500000000000)⟩,
    ⟨areaIndex (0,3,8),true,(64433/200000)⟩,
    ⟨areaIndex (0,3,7),false,(279801/500000)⟩,
    ⟨areaIndex (0,3,7),true,(327123/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(230739193467/250000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,6),true,(22983/200000)⟩,
    ⟨areaIndex (0,2,5),false,(181136267829/250000000000)⟩,
    ⟨areaIndex (0,2,5),true,(191987/500000)⟩,
    ⟨areaIndex (0,2,4),false,(19811252633/25000000000)⟩,
    ⟨areaIndex (0,2,3),true,(1569/5000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(11783267/20000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,7,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,3,5,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def terms15 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .affine (0,2,3,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,2,5,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,6,7)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,3,8,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,4,6,7)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,5,6,7)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,6,8,9)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,2,6,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,3,5,6)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,3,6,8)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,3,6,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,5,8,9)
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .affine (2,5,8,9)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (4,6,8,9)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (4,7,8,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (5,6,8,9)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (5,7,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨6,2,3,7,9⟩
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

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
    clause43]

def steps0 : List Step := [.regular ⟨.polynomial 0,[56,
    60,
    59],⟨areaIndex (6,7,8),false,(440347/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[57,
    61,
    3],⟨areaIndex (0,6,8),false,(263139/500000)⟩⟩,
    .regular ⟨.polynomial 1,[83,
    28,
    75,
    54,
    53],⟨areaIndex (0,2,7),true,(105637/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[81,
    31,
    79,
    35,
    75],⟨areaIndex (2,3,5),true,(2389/12500)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    23,
    61,
    38,
    73],⟨areaIndex (2,7,8),true,(1327/10000)⟩⟩,
    .regular ⟨.polynomial 4,[78,
    24,
    73,
    0,
    61],⟨areaIndex (2,3,8),true,(61457/500000)⟩⟩,
    .regular ⟨.polynomial 5,[82,
    70,
    79,
    72,
    83],⟨areaIndex (0,5,8),true,(75199/500000)⟩⟩,
    .regular ⟨.polynomial 6,[81,
    35,
    80,
    36,
    82],⟨areaIndex (2,6,8),true,(154233/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,8),true,(154233/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(75199/500000)⟩,
    ⟨areaIndex (2,3,8),true,(61457/500000)⟩,
    ⟨areaIndex (2,7,8),true,(1327/10000)⟩,
    ⟨areaIndex (2,3,5),true,(2389/12500)⟩,
    ⟨areaIndex (0,2,7),true,(105637/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263139/500000)⟩,
    ⟨areaIndex (6,7,8),false,(440347/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[5,
    67,
    81,
    68,
    64],⟨areaIndex (0,2,6),true,(57459/500000)⟩⟩,
    .regular ⟨.polynomial 8,[82,
    9,
    63,
    1,
    7],⟨areaIndex (2,8,9),true,(14969/100000)⟩⟩,
    .regular ⟨.polynomial 9,[80,
    3,
    78,
    71,
    66],⟨areaIndex (0,3,5),true,(206257/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[81,
    16,
    72,
    30,
    67],⟨areaIndex (3,5,7),true,(207033/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[77,
    71,
    76,
    72,
    68],⟨areaIndex (0,4,6),true,(87231/500000)⟩⟩,
    .regular ⟨.polynomial 12,[73,
    19,
    72,
    20,
    12],⟨areaIndex (0,5,6),true,(88031/500000)⟩⟩,
    .regular ⟨.polynomial 13,[41,
    25,
    9,
    27,
    13],⟨areaIndex (2,4,7),true,(129633/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[36,
    21,
    35,
    22,
    14],⟨areaIndex (3,5,6),true,(164277/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,6),true,(164277/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129633/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(88031/500000)⟩,
    ⟨areaIndex (0,4,6),true,(87231/500000)⟩,
    ⟨areaIndex (3,5,7),true,(207033/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(206257/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(14969/100000)⟩,
    ⟨areaIndex (0,2,6),true,(57459/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [61,
    96] ⟨areaIndex (0,3,9),true,(136463/1000000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [29,
    15] ⟨areaIndex (0,4,8),true,(17823/125000)⟩,
    .support 17 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [39,
    51] ⟨areaIndex (2,3,6),true,(13237/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[99,
    67,
    90,
    98,
    81,
    60,
    43],⟨areaIndex (4,6,9),true,(53839/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[95,
    49,
    6,
    11,
    93,
    48],⟨areaIndex (2,6,8),true,(30847/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[96,
    50,
    7,
    12,
    91,
    55,
    9],⟨areaIndex (3,6,7),true,(141137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[97,
    51,
    8,
    13,
    87,
    7,
    38],⟨areaIndex (4,6,7),true,(35649/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[98,
    52,
    9,
    14,
    80,
    18,
    28],⟨areaIndex (6,7,8),true,(252799/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(252799/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(35649/250000)⟩,
    ⟨areaIndex (3,6,7),true,(141137/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(30847/200000)⟩,
    ⟨areaIndex (4,6,9),true,(53839/500000)⟩,
    ⟨areaIndex (2,3,6),true,(13237/125000)⟩,
    ⟨areaIndex (0,4,8),true,(17823/125000)⟩,
    ⟨areaIndex (0,3,9),true,(136463/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[22,
    24,
    78,
    82,
    95,
    91],⟨areaIndex (0,3,9),false,(430947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[23,
    25,
    79,
    83,
    14,
    9,
    47],⟨areaIndex (3,5,9),false,(75777/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[24,
    26,
    80,
    84,
    96,
    4,
    45],⟨areaIndex (3,7,9),true,(71439/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[25,
    27,
    81,
    85,
    88,
    34,
    31],⟨areaIndex (5,7,9),false,(11701/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[26,
    28,
    82,
    86,
    85,
    4],⟨areaIndex (7,8,9),true,(41777/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[85,
    5,
    88,
    89,
    85],⟨areaIndex (0,6,8),false,(526241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[86,
    6,
    89,
    90,
    102,
    25],⟨areaIndex (2,6,8),false,(414519/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[87,
    2,
    85,
    86,
    87],⟨areaIndex (0,7,9),false,(152983/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,7,9),false,(152983/250000)⟩,
    ⟨areaIndex (2,6,8),false,(414519/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526241/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(41777/250000)⟩,
    ⟨areaIndex (5,7,9),false,(11701/25000)⟩,
    ⟨areaIndex (3,7,9),true,(71439/500000)⟩,
    ⟨areaIndex (3,5,9),false,(75777/250000)⟩,
    ⟨areaIndex (0,3,9),false,(430947/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    33,
    90,
    92,
    113,
    84,
    82],⟨areaIndex (1,2,6),true,(25751/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[86,
    62,
    73,
    0,
    80,
    27,
    56],⟨areaIndex (3,6,8),true,(91061/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[80,
    0,
    71,
    82,
    86,
    68,
    29],⟨areaIndex (2,6,7),true,(98409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[77,
    12,
    73,
    78,
    80,
    59,
    8],⟨areaIndex (3,6,9),true,(8487/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[61,
    44,
    54,
    60,
    107,
    23,
    95],⟨areaIndex (0,6,9),true,(152769/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[62,
    45,
    55,
    61,
    107,
    102,
    94],⟨areaIndex (0,7,9),true,(409087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[63,
    46,
    56,
    62,
    87,
    82,
    77],⟨areaIndex (1,5,9),true,(2491/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[64,
    47,
    57,
    63,
    35,
    70,
    67],⟨areaIndex (2,5,9),true,(42289/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9),true,(42289/250000)⟩,
    ⟨areaIndex (1,5,9),true,(2491/12500)⟩,
    ⟨areaIndex (0,7,9),true,(409087/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152769/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(8487/62500)⟩,
    ⟨areaIndex (2,6,7),true,(98409/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(91061/500000)⟩,
    ⟨areaIndex (1,2,6),true,(25751/200000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[65,
    48,
    58,
    64,
    21,
    70,
    19],⟨areaIndex (2,6,9),true,(106543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[66,
    49,
    59,
    65,
    25,
    58,
    47],⟨areaIndex (5,6,9),true,(37623/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[67,
    50,
    60,
    66,
    30,
    58,
    47],⟨areaIndex (5,7,9),true,(88303/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[68,
    51,
    61,
    67,
    21,
    20,
    19],⟨areaIndex (6,7,9),true,(161803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[54,
    15,
    52,
    53,
    110,
    105,
    37],⟨areaIndex (0,5,9),true,(69873/500000)⟩⟩,
    .regular ⟨.polynomial 18,[116,
    36,
    26],⟨areaIndex (0,2,3),true,(156907/500000)⟩⟩,
    .regular ⟨.polynomial 19,[32,
    37,
    75],⟨areaIndex (0,2,5),true,(19199/50000)⟩⟩,
    .regular ⟨.polynomial 20,[118,
    107,
    25],⟨areaIndex (0,3,7),true,(327137/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7),true,(327137/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(19199/50000)⟩,
    ⟨areaIndex (0,2,3),true,(156907/500000)⟩,
    ⟨areaIndex (0,5,9),true,(69873/500000)⟩,
    ⟨areaIndex (6,7,9),true,(161803/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(88303/500000)⟩,
    ⟨areaIndex (5,6,9),true,(37623/250000)⟩,
    ⟨areaIndex (2,6,9),true,(106543/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 21,[102,
    31,
    66],⟨areaIndex (0,3,8),true,(322463/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[36,
    109,
    26],⟨areaIndex (0,4,7),true,(205029/500000)⟩⟩,
    .regular ⟨.polynomial 23,[36,
    110,
    57],⟨areaIndex (0,5,7),true,(405591/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[105,
    14,
    51],⟨areaIndex (0,6,8),true,(338769/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    88,
    11],⟨areaIndex (1,2,9),true,(164149/500000)⟩⟩,
    .regular ⟨.polynomial 26,[93,
    101,
    37],⟨areaIndex (1,3,5),true,(191299/500000)⟩⟩,
    .regular ⟨.polynomial 27,[102,
    91,
    20],⟨areaIndex (1,3,8),true,(184061/500000)⟩⟩,
    .regular ⟨.polynomial 28,[103,
    91,
    19],⟨areaIndex (1,3,9),true,(5028/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,3,9),true,(5028/15625)⟩,
    ⟨areaIndex (1,3,8),true,(184061/500000)⟩,
    ⟨areaIndex (1,3,5),true,(191299/500000)⟩,
    ⟨areaIndex (1,2,9),true,(164149/500000)⟩,
    ⟨areaIndex (0,6,8),true,(338769/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(405591/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205029/500000)⟩,
    ⟨areaIndex (0,3,8),true,(322463/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 29,[91,
    17,
    59],⟨areaIndex (1,5,8),true,(1204/3125)⟩⟩,
    .regular ⟨.polynomial 30,[47,
    17,
    60],⟨areaIndex (2,5,8),true,(205923/500000)⟩⟩,
    .regular ⟨.polynomial 31,[66,
    38,
    58],⟨areaIndex (4,6,8),true,(146839/500000)⟩⟩,
    .regular ⟨.polynomial 32,[67,
    68,
    30],⟨areaIndex (4,7,8),true,(193917/500000)⟩⟩,
    .regular ⟨.polynomial 33,[63,
    18,
    60],⟨areaIndex (5,6,8),true,(84123/250000)⟩⟩,
    .regular ⟨.polynomial 34,[64,
    18,
    32],⟨areaIndex (5,7,8),true,(218357/500000)⟩⟩,
    .regular ⟨.polynomial 0,[118,
    122,
    10],⟨areaIndex (6,7,8),false,(440271/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    57,
    135],⟨areaIndex (2,3,5),true,(191167/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,5),true,(191167/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(440271/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(218357/500000)⟩,
    ⟨areaIndex (5,6,8),true,(84123/250000)⟩,
    ⟨areaIndex (4,7,8),true,(193917/500000)⟩,
    ⟨areaIndex (4,6,8),true,(146839/500000)⟩,
    ⟨areaIndex (2,5,8),true,(205923/500000)⟩,
    ⟨areaIndex (1,5,8),true,(1204/3125)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 4,[137,
    83,
    15,
    59,
    120],⟨areaIndex (2,3,8),true,(122959/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    47,
    138,
    131,
    142],⟨areaIndex (0,5,8),true,(150399/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[63,
    14,
    139,
    126,
    122],⟨areaIndex (0,2,6),true,(114927/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[129,
    40,
    29,
    91,
    42],⟨areaIndex (4,7,9),true,(127867/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[20,
    2,
    19,
    17,
    124],⟨areaIndex (0,3,5),true,(129/625)⟩⟩,
    .regular ⟨.polynomial 10,[21,
    7,
    18,
    88,
    125],⟨areaIndex (3,5,7),true,(207083/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    2,
    32,
    84,
    42],⟨areaIndex (0,4,9),true,(14933/125000)⟩⟩,
    .regular ⟨.polynomial 12,[131,
    10,
    19,
    78,
    8],⟨areaIndex (0,5,6),true,(176131/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,6),true,(176131/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(14933/125000)⟩,
    ⟨areaIndex (3,5,7),true,(207083/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(129/625)⟩,
    ⟨areaIndex (4,7,9),true,(127867/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114927/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150399/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122959/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 37,[39,
    13,
    109,
    102,
    41],⟨areaIndex (1,4,6),true,(22417/200000)⟩⟩,
    .regular ⟨.polynomial 38,[40,
    12,
    110,
    102,
    42],⟨areaIndex (1,5,6),true,(125383/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[18,
    88,
    35,
    98,
    48],⟨areaIndex (1,4,9),true,(39969/250000)⟩⟩,
    .regular ⟨.polynomial 13,[40,
    15,
    70,
    52,
    12],⟨areaIndex (2,4,7),true,(129667/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[105,
    52,
    41,
    15,
    45],⟨areaIndex (5,6,7),true,(68301/500000)⟩⟩,
    .regular ⟨.polynomial 14,[55,
    16,
    43,
    0,
    14],⟨areaIndex (3,5,6),true,(263/1600)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    158] ⟨areaIndex (0,3,9),true,(68233/500000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    49] ⟨areaIndex (0,4,8),true,(142607/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,8),true,(142607/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(68233/500000)⟩,
    ⟨areaIndex (3,5,6),true,(263/1600)⟩,
    ⟨areaIndex (5,6,7),true,(68301/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129667/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(39969/250000)⟩,
    ⟨areaIndex (1,5,6),true,(125383/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(22417/200000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 17 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [58,
    113] ⟨areaIndex (2,3,6),true,(52953/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[161,
    129,
    152,
    160,
    10,
    6,
    105],⟨areaIndex (4,6,9),true,(107733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[157,
    111,
    10,
    15,
    155,
    24],⟨areaIndex (2,6,8),true,(77129/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[158,
    112,
    11,
    16,
    35,
    117,
    13],⟨areaIndex (3,6,7),true,(35287/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[159,
    113,
    12,
    17,
    34,
    8,
    100],⟨areaIndex (4,6,7),true,(142609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[160,
    114,
    13,
    18,
    142,
    80,
    23],⟨areaIndex (6,7,8),true,(252821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[56,
    86,
    140,
    49,
    157,
    153],⟨areaIndex (0,3,9),false,(430929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[57,
    87,
    141,
    50,
    160,
    4],⟨areaIndex (2,8,9),true,(29941/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,8,9),true,(29941/200000)⟩,
    ⟨areaIndex (0,3,9),false,(430929/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252821/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142609/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35287/250000)⟩,
    ⟨areaIndex (2,6,8),true,(77129/500000)⟩,
    ⟨areaIndex (4,6,9),true,(107733/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52953/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    88,
    142,
    51,
    19,
    10,
    110],⟨areaIndex (3,5,9),false,(303047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    89,
    143,
    52,
    41,
    5,
    108],⟨areaIndex (3,7,9),true,(71443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    90,
    144,
    53,
    39,
    13,
    94],⟨areaIndex (5,7,9),false,(467999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    91,
    145,
    54,
    148,
    5],⟨areaIndex (7,8,9),true,(167123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[148,
    6,
    40,
    152,
    42,
    12],⟨areaIndex (0,4,6),true,(174507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[149,
    7,
    41,
    153,
    149],⟨areaIndex (0,6,8),false,(526219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[150,
    8,
    42,
    154,
    166,
    89],⟨areaIndex (2,6,8),false,(414427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[151,
    3,
    149,
    57,
    151],⟨areaIndex (0,7,9),false,(611917/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,9),false,(611917/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414427/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526219/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174507/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(167123/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(467999/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(71443/500000)⟩,
    ⟨areaIndex (3,5,9),false,(303047/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    156,
    177,
    148,
    43],⟨areaIndex (1,2,6),true,(3219/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[150,
    126,
    23,
    0,
    42,
    32,
    120],⟨areaIndex (3,6,8),true,(182157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[140,
    13,
    136,
    25,
    42,
    122,
    8],⟨areaIndex (3,6,9),true,(135799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[124,
    107,
    117,
    123,
    170,
    6,
    47],⟨areaIndex (0,6,9),true,(152791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[125,
    108,
    118,
    124,
    52,
    50,
    157],⟨areaIndex (0,7,9),true,(409099/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[126,
    109,
    119,
    125,
    47,
    145,
    44],⟨areaIndex (1,5,9),true,(39861/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[127,
    110,
    120,
    126,
    38,
    133,
    44],⟨areaIndex (2,5,9),true,(33837/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[128,
    111,
    121,
    127,
    22,
    133,
    20],⟨areaIndex (2,6,9),true,(106549/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,6,9),true,(106549/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(33837/200000)⟩,
    ⟨areaIndex (1,5,9),true,(39861/200000)⟩,
    ⟨areaIndex (0,7,9),true,(409099/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152791/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135799/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(182157/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(3219/25000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[129,
    112,
    122,
    128,
    26,
    121,
    43],⟨areaIndex (5,6,9),true,(37631/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[130,
    113,
    123,
    129,
    35,
    121,
    43],⟨areaIndex (5,7,9),true,(44159/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[131,
    114,
    124,
    130,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(20227/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[117,
    15,
    115,
    39,
    173,
    56,
    41],⟨areaIndex (0,5,9),true,(139757/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[179,
    41,
    27],⟨areaIndex (0,2,3),true,(313833/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[37,
    42,
    138],⟨areaIndex (0,2,5),true,(192029/500000)⟩⟩,
    .regular ⟨.polynomial 20,[181,
    170,
    26],⟨areaIndex (0,3,7),true,(81787/250000)⟩⟩,
    .regular ⟨.polynomial 21,[165,
    32,
    129],⟨areaIndex (0,3,8),true,(161233/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,8),true,(161233/500000)⟩,
    ⟨areaIndex (0,3,7),true,(81787/250000)⟩,
    ⟨areaIndex (0,2,5),true,(192029/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313833/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(139757/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(20227/125000)⟩,
    ⟨areaIndex (5,7,9),true,(44159/250000)⟩,
    ⟨areaIndex (5,6,9),true,(37631/250000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 22,[19,
    172,
    27],⟨areaIndex (0,4,7),true,(102529/250000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    173,
    36],⟨areaIndex (0,5,7),true,(405733/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[168,
    14,
    114],⟨areaIndex (0,6,8),true,(338791/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[18,
    151,
    11],⟨areaIndex (1,2,9),true,(328309/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[42,
    164,
    38],⟨areaIndex (1,3,5),true,(191379/500000)⟩⟩,
    .regular ⟨.polynomial 27,[165,
    154,
    19],⟨areaIndex (1,3,8),true,(368157/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[166,
    154,
    19],⟨areaIndex (1,3,9),true,(321799/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[154,
    17,
    122],⟨areaIndex (1,5,8),true,(77061/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,5,8),true,(77061/200000)⟩,
    ⟨areaIndex (1,3,9),true,(321799/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(368157/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(191379/500000)⟩,
    ⟨areaIndex (1,2,9),true,(328309/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338791/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(405733/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102529/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 30,[32,
    17,
    123],⟨areaIndex (2,5,8),true,(41189/100000)⟩⟩,
    .regular ⟨.polynomial 31,[129,
    39,
    121],⟨areaIndex (4,6,8),true,(293733/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[130,
    54,
    30],⟨areaIndex (4,7,8),true,(38799/100000)⟩⟩,
    .regular ⟨.polynomial 33,[126,
    18,
    123],⟨areaIndex (5,6,8),true,(84131/250000)⟩⟩,
    .regular ⟨.polynomial 34,[127,
    18,
    32],⟨areaIndex (5,7,8),true,(436759/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[181,
    185,
    10],⟨areaIndex (6,7,8),false,(440249/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    198],⟨areaIndex (2,3,5),true,(9561/50000)⟩⟩,
    .regular ⟨.polynomial 4,[200,
    146,
    15,
    122,
    183],⟨areaIndex (2,3,8),true,(1537/12500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,8),true,(1537/12500)⟩,
    ⟨areaIndex (2,3,5),true,(9561/50000)⟩,
    ⟨areaIndex (6,7,8),false,(440249/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436759/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(84131/250000)⟩,
    ⟨areaIndex (4,7,8),true,(38799/100000)⟩,
    ⟨areaIndex (4,6,8),true,(293733/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(41189/100000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 5,[18,
    48,
    201,
    194,
    205],⟨areaIndex (0,5,8),true,(6017/40000)⟩⟩,
    .regular ⟨.polynomial 7,[126,
    14,
    202,
    189,
    185],⟨areaIndex (0,2,6),true,(11493/100000)⟩⟩,
    .regular ⟨.polynomial 35,[59,
    40,
    29,
    154,
    43],⟨areaIndex (4,7,9),true,(1279/10000)⟩⟩,
    .regular ⟨.polynomial 9,[20,
    2,
    19,
    17,
    187],⟨areaIndex (0,3,5),true,(41293/200000)⟩⟩,
    .regular ⟨.polynomial 10,[21,
    7,
    18,
    151,
    188],⟨areaIndex (3,5,7),true,(207121/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[199,
    10,
    20,
    148,
    196],⟨areaIndex (4,5,7),true,(3721/40000)⟩⟩,
    .regular ⟨.polynomial 36,[26,
    3,
    33,
    148,
    43],⟨areaIndex (0,4,9),true,(119489/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[195,
    11,
    20,
    58,
    9],⟨areaIndex (0,5,6),true,(176209/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,6),true,(176209/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119489/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(3721/40000)⟩,
    ⟨areaIndex (3,5,7),true,(207121/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(41293/200000)⟩,
    ⟨areaIndex (4,7,9),true,(1279/10000)⟩,
    ⟨areaIndex (0,2,6),true,(11493/100000)⟩,
    ⟨areaIndex (0,5,8),true,(6017/40000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 37,[39,
    14,
    173,
    166,
    41],⟨areaIndex (1,4,6),true,(11213/100000)⟩⟩,
    .regular ⟨.polynomial 38,[40,
    13,
    174,
    166,
    42],⟨areaIndex (1,5,6),true,(5017/40000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    152,
    36,
    162,
    49],⟨areaIndex (1,4,9),true,(79959/500000)⟩⟩,
    .regular ⟨.polynomial 13,[104,
    16,
    134,
    54,
    13],⟨areaIndex (2,4,7),true,(8107/62500)⟩⟩,
    .regular ⟨.polynomial 40,[169,
    54,
    105,
    16,
    45],⟨areaIndex (5,6,7),true,(34161/250000)⟩⟩,
    .regular ⟨.polynomial 14,[57,
    17,
    43,
    0,
    15],⟨areaIndex (3,5,6),true,(16443/100000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [23,
    222] ⟨areaIndex (0,3,9),true,(136469/1000000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    49] ⟨areaIndex (0,4,8),true,(1783/12500)⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,8),true,(1783/12500)⟩,
    ⟨areaIndex (0,3,9),true,(136469/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(16443/100000)⟩,
    ⟨areaIndex (5,6,7),true,(34161/250000)⟩,
    ⟨areaIndex (2,4,7),true,(8107/62500)⟩,
    ⟨areaIndex (1,4,9),true,(79959/500000)⟩,
    ⟨areaIndex (1,5,6),true,(5017/40000)⟩,
    ⟨areaIndex (1,4,6),true,(11213/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.support 17 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [60,
    177] ⟨areaIndex (2,3,6),true,(21183/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[225,
    193,
    216,
    224,
    10,
    6,
    169],⟨areaIndex (4,6,9),true,(3367/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[221,
    175,
    10,
    16,
    219,
    25],⟨areaIndex (2,6,8),true,(154267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[222,
    176,
    11,
    17,
    36,
    181,
    14],⟨areaIndex (3,6,7),true,(35289/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[223,
    177,
    12,
    18,
    35,
    8,
    14],⟨areaIndex (4,6,7),true,(142647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[224,
    178,
    13,
    19,
    206,
    144,
    24],⟨areaIndex (6,7,8),true,(252829/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[56,
    150,
    204,
    50,
    221,
    217],⟨areaIndex (0,3,9),false,(215459/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[57,
    151,
    205,
    51,
    224,
    4],⟨areaIndex (2,8,9),true,(149713/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,8,9),true,(149713/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(215459/500000)⟩,
    ⟨areaIndex (6,7,8),true,(252829/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142647/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35289/250000)⟩,
    ⟨areaIndex (2,6,8),true,(154267/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(3367/31250)⟩,
    ⟨areaIndex (2,3,6),true,(21183/200000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    152,
    206,
    52,
    20,
    10,
    174],⟨areaIndex (3,5,9),false,(151507/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    153,
    207,
    53,
    42,
    5,
    172],⟨areaIndex (3,7,9),true,(35723/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    154,
    208,
    54,
    40,
    13,
    158],⟨areaIndex (5,7,9),false,(467949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    155,
    209,
    55,
    212,
    5],⟨areaIndex (7,8,9),true,(41783/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[212,
    6,
    41,
    216,
    43,
    12],⟨areaIndex (0,4,6),true,(174543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[213,
    7,
    42,
    217,
    213],⟨areaIndex (0,6,8),false,(526211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[214,
    8,
    43,
    218,
    230,
    153],⟨areaIndex (2,6,8),false,(259/625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[215,
    9,
    44,
    219,
    225,
    25,
    174],⟨areaIndex (4,5,6),true,(93009/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,5,6),true,(93009/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(259/625)⟩,
    ⟨areaIndex (0,6,8),false,(526211/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174543/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(41783/250000)⟩,
    ⟨areaIndex (5,7,9),false,(467949/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(35723/250000)⟩,
    ⟨areaIndex (3,5,9),false,(151507/500000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[216,
    4,
    214,
    59,
    216],⟨areaIndex (0,7,9),false,(152977/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[217,
    5,
    215,
    60,
    227,
    27,
    176],⟨areaIndex (4,5,9),true,(46501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[1,
    55,
    62,
    222,
    243,
    214,
    46],⟨areaIndex (1,2,6),true,(128763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[216,
    192,
    25,
    0,
    45,
    35,
    186],⟨areaIndex (3,6,8),true,(182163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[206,
    15,
    202,
    27,
    45,
    188,
    10],⟨areaIndex (3,6,9),true,(67907/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[190,
    173,
    183,
    189,
    236,
    8,
    50],⟨areaIndex (0,6,9),true,(152801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[191,
    174,
    184,
    190,
    55,
    53,
    223],⟨areaIndex (0,7,9),true,(409117/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[192,
    175,
    185,
    191,
    50,
    211,
    47],⟨areaIndex (1,5,9),true,(199339/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,5,9),true,(199339/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409117/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152801/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(67907/500000)⟩,
    ⟨areaIndex (3,6,8),true,(182163/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128763/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(46501/500000)⟩,
    ⟨areaIndex (0,7,9),false,(152977/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[193,
    176,
    186,
    192,
    41,
    199,
    47],⟨areaIndex (2,5,9),true,(169203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[194,
    177,
    187,
    193,
    24,
    199,
    22],⟨areaIndex (2,6,9),true,(13319/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[195,
    178,
    188,
    194,
    28,
    10,
    46],⟨areaIndex (5,6,9),true,(30109/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[196,
    179,
    189,
    195,
    38,
    37,
    46],⟨areaIndex (5,7,9),true,(176667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[197,
    180,
    190,
    196,
    24,
    23,
    22],⟨areaIndex (6,7,9),true,(16183/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[183,
    17,
    181,
    42,
    239,
    59,
    44],⟨areaIndex (0,5,9),true,(6989/50000)⟩⟩,
    .regular ⟨.polynomial 18,[245,
    44,
    29],⟨areaIndex (0,2,3),true,(62769/200000)⟩⟩,
    .regular ⟨.polynomial 19,[39,
    45,
    204],⟨areaIndex (0,2,5),true,(384139/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,5),true,(384139/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(62769/200000)⟩,
    ⟨areaIndex (0,5,9),true,(6989/50000)⟩,
    ⟨areaIndex (6,7,9),true,(16183/100000)⟩,
    ⟨areaIndex (5,7,9),true,(176667/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(30109/200000)⟩,
    ⟨areaIndex (2,6,9),true,(13319/125000)⟩,
    ⟨areaIndex (2,5,9),true,(169203/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 20,[247,
    236,
    28],⟨areaIndex (0,3,7),true,(81789/250000)⟩⟩,
    .regular ⟨.polynomial 21,[231,
    34,
    195],⟨areaIndex (0,3,8),true,(322469/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[21,
    238,
    29],⟨areaIndex (0,4,7),true,(41019/100000)⟩⟩,
    .regular ⟨.polynomial 23,[43,
    239,
    38],⟨areaIndex (0,5,7),true,(405853/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[234,
    14,
    180],⟨areaIndex (0,6,8),true,(338801/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[18,
    217,
    11],⟨areaIndex (1,2,9),true,(65663/200000)⟩⟩,
    .regular ⟨.polynomial 26,[44,
    230,
    40],⟨areaIndex (1,3,5),true,(76571/200000)⟩⟩,
    .regular ⟨.polynomial 27,[231,
    220,
    19],⟨areaIndex (1,3,8),true,(368163/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,3,8),true,(368163/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(76571/200000)⟩,
    ⟨areaIndex (1,2,9),true,(65663/200000)⟩,
    ⟨areaIndex (0,6,8),true,(338801/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(405853/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(41019/100000)⟩,
    ⟨areaIndex (0,3,8),true,(322469/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(81789/250000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 28,[232,
    220,
    19],⟨areaIndex (1,3,9),true,(160907/500000)⟩⟩,
    .regular ⟨.polynomial 29,[220,
    17,
    188],⟨areaIndex (1,5,8),true,(385339/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[34,
    17,
    189],⟨areaIndex (2,5,8),true,(102979/250000)⟩⟩,
    .regular ⟨.polynomial 31,[195,
    41,
    187],⟨areaIndex (4,6,8),true,(18359/62500)⟩⟩,
    .regular ⟨.polynomial 32,[196,
    57,
    32],⟨areaIndex (4,7,8),true,(6063/15625)⟩⟩,
    .regular ⟨.polynomial 33,[192,
    18,
    189],⟨areaIndex (5,6,8),true,(67309/200000)⟩⟩,
    .regular ⟨.polynomial 34,[193,
    18,
    34],⟨areaIndex (5,7,8),true,(436799/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[247,
    251,
    10],⟨areaIndex (6,7,8),false,(440239/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (6,7,8),false,(440239/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436799/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(67309/200000)⟩,
    ⟨areaIndex (4,7,8),true,(6063/15625)⟩,
    ⟨areaIndex (4,6,8),true,(18359/62500)⟩,
    ⟨areaIndex (2,5,8),true,(102979/250000)⟩,
    ⟨areaIndex (1,5,8),true,(385339/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(160907/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 2,[17,
    5,
    16,
    64,
    264],⟨areaIndex (2,3,5),true,(38249/200000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    49,
    266,
    259,
    270],⟨areaIndex (0,5,8),true,(30091/200000)⟩⟩,
    .regular ⟨.polynomial 6,[64,
    7,
    267,
    223,
    269],⟨areaIndex (2,6,8),true,(154271/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[192,
    14,
    268,
    255,
    251],⟨areaIndex (0,2,6),true,(114931/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[269,
    196,
    250,
    1,
    38],⟨areaIndex (2,8,9),true,(37429/250000)⟩⟩,
    .regular ⟨.polynomial 35,[62,
    43,
    30,
    221,
    46],⟨areaIndex (4,7,9),true,(127917/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[21,
    4,
    20,
    18,
    254],⟨areaIndex (0,3,5),true,(51631/250000)⟩⟩,
    .regular ⟨.polynomial 10,[22,
    8,
    19,
    218,
    255],⟨areaIndex (3,5,7),true,(207153/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,5,7),true,(207153/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(51631/250000)⟩,
    ⟨areaIndex (4,7,9),true,(127917/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(37429/250000)⟩,
    ⟨areaIndex (0,2,6),true,(114931/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(154271/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(30091/200000)⟩,
    ⟨areaIndex (2,3,5),true,(38249/200000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 41,[266,
    11,
    21,
    215,
    263],⟨areaIndex (4,5,7),true,(46519/500000)⟩⟩,
    .regular ⟨.polynomial 36,[27,
    3,
    34,
    39,
    46],⟨areaIndex (0,4,9),true,(119519/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[23,
    21,
    58,
    262,
    258],⟨areaIndex (0,4,6),true,(174577/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[263,
    13,
    22,
    62,
    11],⟨areaIndex (0,5,6),true,(176253/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[41,
    16,
    241,
    234,
    45],⟨areaIndex (1,4,6),true,(112143/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[42,
    15,
    242,
    234,
    46],⟨areaIndex (1,5,6),true,(62721/500000)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    44,
    38,
    230,
    53],⟨areaIndex (1,4,9),true,(9997/62500)⟩⟩,
    .regular ⟨.polynomial 13,[172,
    18,
    202,
    58,
    15],⟨areaIndex (2,4,7),true,(16217/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,7),true,(16217/125000)⟩,
    ⟨areaIndex (1,4,9),true,(9997/62500)⟩,
    ⟨areaIndex (1,5,6),true,(62721/500000)⟩,
    ⟨areaIndex (1,4,6),true,(112143/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176253/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174577/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119519/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(46519/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 40,[237,
    58,
    173,
    18,
    49],⟨areaIndex (5,6,7),true,(6833/50000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    19,
    45,
    0,
    17],⟨areaIndex (3,5,6),true,(32891/200000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [25,
    290] ⟨areaIndex (0,3,9),true,(5459/40000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    53] ⟨areaIndex (0,4,8),true,(142647/1000000)⟩,
    .support 17 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [64,
    245] ⟨areaIndex (2,3,6),true,(105921/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[293,
    261,
    284,
    292,
    11,
    6,
    237],⟨areaIndex (4,6,9),true,(53877/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[289,
    243,
    10,
    18,
    37,
    248,
    14],⟨areaIndex (3,6,7),true,(70581/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[290,
    244,
    11,
    19,
    36,
    7,
    14],⟨areaIndex (4,6,7),true,(142673/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,6,7),true,(142673/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70581/500000)⟩,
    ⟨areaIndex (4,6,9),true,(53877/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105921/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142647/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(5459/40000)⟩,
    ⟨areaIndex (3,5,6),true,(32891/200000)⟩,
    ⟨areaIndex (5,6,7),true,(6833/50000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[291,
    245,
    12,
    20,
    273,
    211,
    25],⟨areaIndex (6,7,8),true,(63209/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[59,
    217,
    271,
    51,
    288,
    284],⟨areaIndex (0,3,9),false,(215457/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    218,
    272,
    52,
    19,
    8,
    240],⟨areaIndex (3,5,9),false,(60599/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    219,
    273,
    53,
    42,
    4,
    238],⟨areaIndex (3,7,9),true,(28579/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    220,
    274,
    54,
    40,
    11,
    224],⟨areaIndex (5,7,9),false,(467919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[63,
    221,
    275,
    55,
    278,
    4],⟨areaIndex (7,8,9),true,(33427/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[278,
    5,
    41,
    282,
    278],⟨areaIndex (0,6,8),false,(131551/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[279,
    6,
    42,
    283,
    295,
    218],⟨areaIndex (2,6,8),false,(103597/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,6,8),false,(103597/250000)⟩,
    ⟨areaIndex (0,6,8),false,(131551/250000)⟩,
    ⟨areaIndex (7,8,9),true,(33427/200000)⟩,
    ⟨areaIndex (5,7,9),false,(467919/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(28579/200000)⟩,
    ⟨areaIndex (3,5,9),false,(60599/200000)⟩,
    ⟨areaIndex (0,3,9),false,(215457/500000)⟩,
    ⟨areaIndex (6,7,8),true,(63209/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[280,
    7,
    43,
    284,
    290,
    23,
    239],⟨areaIndex (4,5,6),true,(46507/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[281,
    3,
    279,
    58,
    281],⟨areaIndex (0,7,9),false,(122381/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[282,
    4,
    280,
    59,
    292,
    25,
    241],⟨areaIndex (4,5,9),true,(23251/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[1,
    54,
    61,
    287,
    308,
    279,
    45],⟨areaIndex (1,2,6),true,(32191/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[281,
    257,
    22,
    0,
    44,
    100,
    251],⟨areaIndex (3,6,8),true,(45541/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[271,
    13,
    267,
    24,
    44,
    253,
    9],⟨areaIndex (3,6,9),true,(8489/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[255,
    238,
    248,
    254,
    301,
    27,
    49],⟨areaIndex (0,6,9),true,(152809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[256,
    239,
    249,
    255,
    54,
    52,
    288],⟨areaIndex (0,7,9),true,(81827/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,9),true,(81827/200000)⟩,
    ⟨areaIndex (0,6,9),true,(152809/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(8489/62500)⟩,
    ⟨areaIndex (3,6,8),true,(45541/250000)⟩,
    ⟨areaIndex (1,2,6),true,(32191/250000)⟩,
    ⟨areaIndex (4,5,9),true,(23251/250000)⟩,
    ⟨areaIndex (0,7,9),false,(122381/200000)⟩,
    ⟨areaIndex (4,5,6),true,(46507/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[257,
    240,
    250,
    256,
    49,
    276,
    46],⟨areaIndex (1,5,9),true,(199363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[258,
    241,
    251,
    257,
    40,
    264,
    46],⟨areaIndex (2,5,9),true,(42303/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[259,
    242,
    252,
    258,
    24,
    9,
    44],⟨areaIndex (5,6,9),true,(150557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[260,
    243,
    253,
    259,
    35,
    34,
    44],⟨areaIndex (5,7,9),true,(176689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[246,
    14,
    244,
    38,
    302,
    56,
    42],⟨areaIndex (0,5,9),true,(139801/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[308,
    41,
    24],⟨areaIndex (0,2,3),true,(78463/250000)⟩⟩,
    .regular ⟨.polynomial 19,[34,
    42,
    267],⟨areaIndex (0,2,5),true,(48023/125000)⟩⟩,
    .regular ⟨.polynomial 20,[310,
    299,
    24],⟨areaIndex (0,3,7),true,(163581/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,7),true,(163581/500000)⟩,
    ⟨areaIndex (0,2,5),true,(48023/125000)⟩,
    ⟨areaIndex (0,2,3),true,(78463/250000)⟩,
    ⟨areaIndex (0,5,9),true,(139801/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(176689/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(150557/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(42303/250000)⟩,
    ⟨areaIndex (1,5,9),true,(199363/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 21,[294,
    29,
    258],⟨areaIndex (0,3,8),true,(12899/40000)⟩⟩,
    .regular ⟨.polynomial 22,[38,
    301,
    25],⟨areaIndex (0,4,7),true,(1641/4000)⟩⟩,
    .regular ⟨.polynomial 23,[38,
    302,
    33],⟨areaIndex (0,5,7),true,(405913/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[297,
    12,
    243],⟨areaIndex (0,6,8),true,(338809/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[38,
    292,
    34],⟨areaIndex (1,3,5),true,(382897/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[293,
    282,
    16],⟨areaIndex (1,3,8),true,(92041/250000)⟩⟩,
    .regular ⟨.polynomial 28,[294,
    282,
    16],⟨areaIndex (1,3,9),true,(10057/31250)⟩⟩,
    .regular ⟨.polynomial 29,[282,
    14,
    250],⟨areaIndex (1,5,8),true,(385363/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,5,8),true,(385363/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(10057/31250)⟩,
    ⟨areaIndex (1,3,8),true,(92041/250000)⟩,
    ⟨areaIndex (1,3,5),true,(382897/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338809/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(405913/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(1641/4000)⟩,
    ⟨areaIndex (0,3,8),true,(12899/40000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 30,[51,
    14,
    251],⟨areaIndex (2,5,8),true,(51491/125000)⟩⟩,
    .regular ⟨.polynomial 31,[257,
    35,
    249],⟨areaIndex (4,6,8),true,(146877/500000)⟩⟩,
    .regular ⟨.polynomial 32,[258,
    52,
    28],⟨areaIndex (4,7,8),true,(97013/250000)⟩⟩,
    .regular ⟨.polynomial 33,[254,
    16,
    251],⟨areaIndex (5,6,8),true,(336557/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[255,
    16,
    30],⟨areaIndex (5,7,8),true,(54603/125000)⟩⟩,
    .regular ⟨.polynomial 0,[309,
    313,
    9],⟨areaIndex (6,7,8),false,(440231/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    126,
    326],⟨areaIndex (2,3,5),true,(95629/500000)⟩⟩,
    .regular ⟨.polynomial 4,[328,
    274,
    14,
    250,
    311],⟨areaIndex (2,3,8),true,(122961/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,8),true,(122961/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(95629/500000)⟩,
    ⟨areaIndex (6,7,8),false,(440231/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(54603/125000)⟩,
    ⟨areaIndex (5,6,8),true,(336557/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(97013/250000)⟩,
    ⟨areaIndex (4,6,8),true,(146877/500000)⟩,
    ⟨areaIndex (2,5,8),true,(51491/125000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 5,[17,
    44,
    329,
    322,
    333],⟨areaIndex (0,5,8),true,(150467/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[61,
    8,
    330,
    286,
    332],⟨areaIndex (2,6,8),true,(154273/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[255,
    14,
    331,
    318,
    314],⟨areaIndex (0,2,6),true,(28733/250000)⟩⟩,
    .regular ⟨.polynomial 8,[332,
    259,
    313,
    1,
    36],⟨areaIndex (2,8,9),true,(74859/500000)⟩⟩,
    .regular ⟨.polynomial 35,[58,
    40,
    28,
    284,
    42],⟨areaIndex (4,7,9),true,(127933/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[21,
    4,
    20,
    18,
    317],⟨areaIndex (0,3,5),true,(103277/500000)⟩⟩,
    .regular ⟨.polynomial 10,[22,
    9,
    19,
    281,
    318],⟨areaIndex (3,5,7),true,(207171/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[329,
    12,
    21,
    278,
    326],⟨areaIndex (4,5,7),true,(11631/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,5,7),true,(11631/125000)⟩,
    ⟨areaIndex (3,5,7),true,(207171/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103277/500000)⟩,
    ⟨areaIndex (4,7,9),true,(127933/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(74859/500000)⟩,
    ⟨areaIndex (0,2,6),true,(28733/250000)⟩,
    ⟨areaIndex (2,6,8),true,(154273/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150467/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 36,[27,
    3,
    32,
    37,
    43],⟨areaIndex (0,4,9),true,(59771/500000)⟩⟩,
    .regular ⟨.polynomial 11,[23,
    21,
    53,
    325,
    321],⟨areaIndex (0,4,6),true,(34921/200000)⟩⟩,
    .regular ⟨.polynomial 12,[326,
    14,
    22,
    57,
    12],⟨areaIndex (0,5,6),true,(88137/500000)⟩⟩,
    .regular ⟨.polynomial 42,[324,
    267,
    321,
    50,
    44],⟨areaIndex (7,8,9),true,(83569/500000)⟩⟩,
    .regular ⟨.polynomial 37,[40,
    18,
    305,
    298,
    44],⟨areaIndex (1,4,6),true,(2243/20000)⟩⟩,
    .regular ⟨.polynomial 38,[41,
    17,
    306,
    298,
    45],⟨areaIndex (1,5,6),true,(125451/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[23,
    43,
    37,
    294,
    51],⟨areaIndex (1,4,9),true,(6399/40000)⟩⟩,
    .regular ⟨.polynomial 13,[236,
    20,
    266,
    55,
    17],⟨areaIndex (2,4,7),true,(129751/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,7),true,(129751/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(6399/40000)⟩,
    ⟨areaIndex (1,5,6),true,(125451/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(2243/20000)⟩,
    ⟨areaIndex (7,8,9),true,(83569/500000)⟩,
    ⟨areaIndex (0,5,6),true,(88137/500000)⟩,
    ⟨areaIndex (0,4,6),true,(34921/200000)⟩,
    ⟨areaIndex (0,4,9),true,(59771/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 40,[301,
    55,
    237,
    20,
    48],⟨areaIndex (5,6,7),true,(34167/250000)⟩⟩,
    .regular ⟨.polynomial 14,[58,
    21,
    44,
    0,
    19],⟨areaIndex (3,5,6),true,(16447/100000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [27,
    354] ⟨areaIndex (0,3,9),true,(853/6250)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [25,
    52] ⟨areaIndex (0,4,8),true,(71327/500000)⟩,
    .support 17 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    309] ⟨areaIndex (2,3,6),true,(4237/40000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[357,
    325,
    348,
    356,
    12,
    6,
    301],⟨areaIndex (4,6,9),true,(107761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[353,
    307,
    11,
    19,
    351,
    29],⟨areaIndex (2,6,8),true,(77137/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[354,
    308,
    12,
    20,
    39,
    313,
    16],⟨areaIndex (3,6,7),true,(70583/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,6,7),true,(70583/500000)⟩,
    ⟨areaIndex (2,6,8),true,(77137/500000)⟩,
    ⟨areaIndex (4,6,9),true,(107761/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(4237/40000)⟩,
    ⟨areaIndex (0,4,8),true,(71327/500000)⟩,
    ⟨areaIndex (0,3,9),true,(853/6250)⟩,
    ⟨areaIndex (3,5,6),true,(16447/100000)⟩,
    ⟨areaIndex (5,6,7),true,(34167/250000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[355,
    309,
    13,
    21,
    38,
    8,
    16],⟨areaIndex (4,6,7),true,(35673/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[356,
    310,
    14,
    22,
    338,
    276,
    28],⟨areaIndex (6,7,8),true,(6321/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[59,
    282,
    336,
    51,
    353,
    349],⟨areaIndex (0,3,9),false,(43091/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    283,
    337,
    52,
    21,
    9,
    305],⟨areaIndex (3,5,9),false,(37873/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    284,
    338,
    53,
    44,
    4,
    303],⟨areaIndex (3,7,9),true,(142897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    285,
    339,
    54,
    42,
    12,
    289],⟨areaIndex (5,7,9),false,(233951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[63,
    286,
    340,
    55,
    346,
    32],⟨areaIndex (6,7,9),false,(33523/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[343,
    5,
    43,
    347,
    343],⟨areaIndex (0,6,8),false,(2631/5000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,6,8),false,(2631/5000)⟩,
    ⟨areaIndex (6,7,9),false,(33523/125000)⟩,
    ⟨areaIndex (5,7,9),false,(233951/500000)⟩,
    ⟨areaIndex (3,7,9),true,(142897/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(37873/125000)⟩,
    ⟨areaIndex (0,3,9),false,(43091/100000)⟩,
    ⟨areaIndex (6,7,8),true,(6321/25000)⟩,
    ⟨areaIndex (4,6,7),true,(35673/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[344,
    6,
    44,
    348,
    360,
    283],⟨areaIndex (2,6,8),false,(414379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[345,
    7,
    45,
    349,
    355,
    25,
    304],⟨areaIndex (4,5,6),true,(46509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[346,
    22,
    344,
    58,
    356,
    26,
    305],⟨areaIndex (4,5,9),true,(18601/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[344,
    320,
    21,
    63,
    45,
    35,
    314],⟨areaIndex (3,6,8),true,(36433/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[334,
    11,
    330,
    23,
    45,
    316,
    7],⟨areaIndex (3,6,9),true,(135831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[318,
    301,
    311,
    317,
    364,
    27,
    49],⟨areaIndex (0,6,9),true,(9551/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[319,
    302,
    312,
    318,
    54,
    52,
    351],⟨areaIndex (0,7,9),true,(8183/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[320,
    303,
    313,
    319,
    50,
    339,
    47],⟨areaIndex (1,5,9),true,(319/1600)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,5,9),true,(319/1600)⟩,
    ⟨areaIndex (0,7,9),true,(8183/20000)⟩,
    ⟨areaIndex (0,6,9),true,(9551/62500)⟩,
    ⟨areaIndex (3,6,9),true,(135831/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(36433/200000)⟩,
    ⟨areaIndex (4,5,9),true,(18601/200000)⟩,
    ⟨areaIndex (4,5,6),true,(46509/500000)⟩,
    ⟨areaIndex (2,6,8),false,(414379/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[321,
    304,
    314,
    320,
    41,
    327,
    47],⟨areaIndex (2,5,9),true,(169217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[322,
    305,
    315,
    321,
    20,
    327,
    18],⟨areaIndex (2,6,9),true,(21311/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[323,
    306,
    316,
    322,
    24,
    8,
    46],⟨areaIndex (5,6,9),true,(37641/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[324,
    307,
    317,
    323,
    36,
    35,
    46],⟨areaIndex (5,7,9),true,(176703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[325,
    308,
    318,
    324,
    20,
    19,
    18],⟨areaIndex (6,7,9),true,(80923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[311,
    33,
    309,
    40,
    367,
    58,
    44],⟨areaIndex (0,5,9),true,(139811/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[373,
    43,
    25],⟨areaIndex (0,2,3),true,(313857/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[36,
    44,
    332],⟨areaIndex (0,2,5),true,(192103/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,2,5),true,(192103/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313857/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(139811/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80923/500000)⟩,
    ⟨areaIndex (5,7,9),true,(176703/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(37641/250000)⟩,
    ⟨areaIndex (2,6,9),true,(21311/200000)⟩,
    ⟨areaIndex (2,5,9),true,(169217/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 20,[375,
    364,
    24],⟨areaIndex (0,3,7),true,(163583/500000)⟩⟩,
    .regular ⟨.polynomial 21,[359,
    30,
    323],⟨areaIndex (0,3,8),true,(4031/12500)⟩⟩,
    .regular ⟨.polynomial 22,[40,
    366,
    25],⟨areaIndex (0,4,7),true,(410297/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[40,
    367,
    34],⟨areaIndex (0,5,7),true,(202971/500000)⟩⟩,
    .regular ⟨.polynomial 24,[362,
    14,
    308],⟨areaIndex (0,6,8),true,(5294/15625)⟩⟩,
    .regular ⟨.polynomial 25,[81,
    345,
    11],⟨areaIndex (1,2,9),true,(328319/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[40,
    358,
    36],⟨areaIndex (1,3,5),true,(382921/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[359,
    348,
    19],⟨areaIndex (1,3,8),true,(73633/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,3,8),true,(73633/200000)⟩,
    ⟨areaIndex (1,3,5),true,(382921/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(328319/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(5294/15625)⟩,
    ⟨areaIndex (0,5,7),true,(202971/500000)⟩,
    ⟨areaIndex (0,4,7),true,(410297/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(4031/12500)⟩,
    ⟨areaIndex (0,3,7),true,(163583/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 28,[360,
    348,
    19],⟨areaIndex (1,3,9),true,(321831/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[348,
    17,
    316],⟨areaIndex (1,5,8),true,(3083/8000)⟩⟩,
    .regular ⟨.polynomial 30,[54,
    17,
    317],⟨areaIndex (2,5,8),true,(82387/200000)⟩⟩,
    .regular ⟨.polynomial 31,[323,
    37,
    315],⟨areaIndex (4,6,8),true,(293761/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[324,
    55,
    48],⟨areaIndex (4,7,8),true,(388071/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[320,
    18,
    317],⟨areaIndex (5,6,8),true,(84141/250000)⟩⟩,
    .regular ⟨.polynomial 34,[321,
    18,
    50],⟨areaIndex (5,7,8),true,(436841/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[375,
    379,
    10],⟨areaIndex (6,7,8),false,(13757/31250)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (6,7,8),false,(13757/31250)⟩,
    ⟨areaIndex (5,7,8),true,(436841/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(84141/250000)⟩,
    ⟨areaIndex (4,7,8),true,(388071/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293761/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(82387/200000)⟩,
    ⟨areaIndex (1,5,8),true,(3083/8000)⟩,
    ⟨areaIndex (1,3,9),true,(321831/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 2,[17,
    5,
    16,
    64,
    392],⟨areaIndex (2,3,5),true,(95633/500000)⟩⟩,
    .regular ⟨.polynomial 4,[394,
    340,
    15,
    316,
    377],⟨areaIndex (2,3,8),true,(61481/500000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    46,
    395,
    388,
    399],⟨areaIndex (0,5,8),true,(75237/500000)⟩⟩,
    .regular ⟨.polynomial 7,[320,
    14,
    396,
    383,
    379],⟨areaIndex (0,2,6),true,(114933/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[59,
    39,
    29,
    348,
    41],⟨areaIndex (4,7,9),true,(25589/200000)⟩⟩,
    .regular ⟨.polynomial 9,[20,
    2,
    19,
    17,
    381],⟨areaIndex (0,3,5),true,(20657/100000)⟩⟩,
    .regular ⟨.polynomial 10,[21,
    7,
    18,
    345,
    382],⟨areaIndex (3,5,7),true,(207183/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[393,
    10,
    20,
    342,
    390],⟨areaIndex (4,5,7),true,(18611/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,7),true,(18611/200000)⟩,
    ⟨areaIndex (3,5,7),true,(207183/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(20657/100000)⟩,
    ⟨areaIndex (4,7,9),true,(25589/200000)⟩,
    ⟨areaIndex (0,2,6),true,(114933/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(75237/500000)⟩,
    ⟨areaIndex (2,3,8),true,(61481/500000)⟩,
    ⟨areaIndex (2,3,5),true,(95633/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 36,[26,
    3,
    33,
    37,
    42],⟨areaIndex (0,4,9),true,(119557/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    20,
    53,
    389,
    385],⟨areaIndex (0,4,6),true,(174627/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[390,
    12,
    21,
    57,
    10],⟨areaIndex (0,5,6),true,(88143/500000)⟩⟩,
    .regular ⟨.polynomial 42,[388,
    331,
    385,
    49,
    43],⟨areaIndex (7,8,9),true,(8357/50000)⟩⟩,
    .regular ⟨.polynomial 37,[104,
    16,
    369,
    362,
    43],⟨areaIndex (1,4,6),true,(22431/200000)⟩⟩,
    .regular ⟨.polynomial 38,[105,
    15,
    370,
    362,
    44],⟨areaIndex (1,5,6),true,(25091/200000)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    43,
    38,
    358,
    50],⟨areaIndex (1,4,9),true,(159987/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[300,
    42,
    37,
    55,
    48],⟨areaIndex (2,3,6),true,(10593/100000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,3,6),true,(10593/100000)⟩,
    ⟨areaIndex (1,4,9),true,(159987/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(25091/200000)⟩,
    ⟨areaIndex (1,4,6),true,(22431/200000)⟩,
    ⟨areaIndex (7,8,9),true,(8357/50000)⟩,
    ⟨areaIndex (0,5,6),true,(88143/500000)⟩,
    ⟨areaIndex (0,4,6),true,(174627/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119557/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 13,[301,
    19,
    331,
    55,
    16],⟨areaIndex (2,4,7),true,(129763/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[366,
    55,
    302,
    19,
    48],⟨areaIndex (5,6,7),true,(68337/500000)⟩⟩,
    .regular ⟨.polynomial 14,[58,
    20,
    46,
    0,
    18],⟨areaIndex (3,5,6),true,(164481/1000000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    419] ⟨areaIndex (0,3,9),true,(68241/500000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    52] ⟨areaIndex (0,4,8),true,(142659/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[421,
    389,
    412,
    420,
    12,
    6,
    365],⟨areaIndex (4,6,9),true,(53883/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[417,
    371,
    11,
    18,
    415,
    27],⟨areaIndex (2,6,8),true,(38569/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[418,
    372,
    12,
    19,
    38,
    377,
    16],⟨areaIndex (3,6,7),true,(141169/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,7),true,(141169/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(38569/250000)⟩,
    ⟨areaIndex (4,6,9),true,(53883/500000)⟩,
    ⟨areaIndex (0,4,8),true,(142659/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(68241/500000)⟩,
    ⟨areaIndex (3,5,6),true,(164481/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(68337/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129763/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[419,
    373,
    13,
    20,
    37,
    7,
    16],⟨areaIndex (4,6,7),true,(71353/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[420,
    374,
    14,
    21,
    402,
    340,
    26],⟨areaIndex (6,7,8),true,(63211/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[58,
    346,
    400,
    52,
    417,
    413],⟨areaIndex (0,3,9),false,(107727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[59,
    347,
    401,
    53,
    420,
    4],⟨areaIndex (2,8,9),true,(3743/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    348,
    402,
    54,
    22,
    9,
    370],⟨areaIndex (3,5,9),false,(302977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    349,
    403,
    55,
    44,
    5,
    368],⟨areaIndex (3,7,9),true,(142899/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    350,
    404,
    56,
    42,
    12,
    354],⟨areaIndex (5,7,9),false,(116973/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[63,
    351,
    405,
    57,
    411,
    31],⟨areaIndex (6,7,9),false,(134089/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (6,7,9),false,(134089/500000)⟩,
    ⟨areaIndex (5,7,9),false,(116973/250000)⟩,
    ⟨areaIndex (3,7,9),true,(142899/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(302977/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(3743/25000)⟩,
    ⟨areaIndex (0,3,9),false,(107727/250000)⟩,
    ⟨areaIndex (6,7,8),true,(63211/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71353/500000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[408,
    6,
    43,
    412,
    408],⟨areaIndex (0,6,8),false,(131549/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[409,
    7,
    44,
    413,
    425,
    348],⟨areaIndex (2,6,8),false,(41437/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[410,
    8,
    45,
    414,
    420,
    26,
    369],⟨areaIndex (4,5,6),true,(93021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[411,
    23,
    409,
    60,
    411],⟨areaIndex (0,7,9),false,(6119/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    55,
    62,
    416,
    437,
    408,
    46],⟨areaIndex (1,2,6),true,(25753/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[410,
    386,
    23,
    0,
    45,
    35,
    380],⟨areaIndex (3,6,8),true,(91083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[400,
    13,
    396,
    25,
    45,
    382,
    8],⟨areaIndex (3,6,9),true,(33959/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[384,
    367,
    377,
    383,
    430,
    29,
    50],⟨areaIndex (0,6,9),true,(152821/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,6,9),true,(152821/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33959/250000)⟩,
    ⟨areaIndex (3,6,8),true,(91083/500000)⟩,
    ⟨areaIndex (1,2,6),true,(25753/200000)⟩,
    ⟨areaIndex (0,7,9),false,(6119/10000)⟩,
    ⟨areaIndex (4,5,6),true,(93021/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(41437/100000)⟩,
    ⟨areaIndex (0,6,8),false,(131549/250000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[385,
    368,
    378,
    384,
    55,
    53,
    417],⟨areaIndex (0,7,9),true,(409161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[386,
    369,
    379,
    385,
    50,
    405,
    47],⟨areaIndex (1,5,9),true,(199381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[387,
    370,
    380,
    386,
    41,
    393,
    47],⟨areaIndex (2,5,9),true,(169219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[388,
    371,
    381,
    387,
    27,
    393,
    20],⟨areaIndex (2,6,9),true,(26639/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[389,
    372,
    382,
    388,
    25,
    9,
    46],⟨areaIndex (5,6,9),true,(15057/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[390,
    373,
    383,
    389,
    38,
    37,
    46],⟨areaIndex (5,7,9),true,(22089/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[376,
    34,
    374,
    41,
    432,
    58,
    43],⟨areaIndex (0,5,9),true,(139817/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[438,
    43,
    31],⟨areaIndex (0,2,3),true,(313863/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,2,3),true,(313863/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(139817/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(22089/125000)⟩,
    ⟨areaIndex (5,6,9),true,(15057/100000)⟩,
    ⟨areaIndex (2,6,9),true,(26639/250000)⟩,
    ⟨areaIndex (2,5,9),true,(169219/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199381/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409161/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 19,[37,
    44,
    397],⟨areaIndex (0,2,5),true,(384219/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[440,
    429,
    25],⟨areaIndex (0,3,7),true,(327169/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[424,
    30,
    388],⟨areaIndex (0,3,8),true,(161241/500000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    431,
    26],⟨areaIndex (0,4,7),true,(410333/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    432,
    34],⟨areaIndex (0,5,7),true,(10149/25000)⟩⟩,
    .regular ⟨.polynomial 24,[427,
    13,
    373],⟨areaIndex (0,6,8),true,(338821/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[40,
    422,
    35],⟨areaIndex (1,3,5),true,(47867/125000)⟩⟩,
    .regular ⟨.polynomial 27,[423,
    412,
    17],⟨areaIndex (1,3,8),true,(184083/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,3,8),true,(184083/500000)⟩,
    ⟨areaIndex (1,3,5),true,(47867/125000)⟩,
    ⟨areaIndex (0,6,8),true,(338821/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(10149/25000)⟩,
    ⟨areaIndex (0,4,7),true,(410333/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(161241/500000)⟩,
    ⟨areaIndex (0,3,7),true,(327169/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(384219/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 28,[424,
    412,
    17],⟨areaIndex (1,3,9),true,(80459/250000)⟩⟩,
    .regular ⟨.polynomial 29,[412,
    15,
    380],⟨areaIndex (1,5,8),true,(385381/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[30,
    15,
    381],⟨areaIndex (2,5,8),true,(411939/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[387,
    37,
    379],⟨areaIndex (4,6,8),true,(146883/500000)⟩⟩,
    .regular ⟨.polynomial 32,[388,
    55,
    48],⟨areaIndex (4,7,8),true,(77617/200000)⟩⟩,
    .regular ⟨.polynomial 33,[384,
    16,
    381],⟨areaIndex (5,6,8),true,(33657/100000)⟩⟩,
    .regular ⟨.polynomial 34,[385,
    16,
    50],⟨areaIndex (5,7,8),true,(109213/250000)⟩⟩,
    .regular ⟨.polynomial 0,[439,
    443,
    9],⟨areaIndex (6,7,8),false,(440219/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (6,7,8),false,(440219/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(109213/250000)⟩,
    ⟨areaIndex (5,6,8),true,(33657/100000)⟩,
    ⟨areaIndex (4,7,8),true,(77617/200000)⟩,
    ⟨areaIndex (4,6,8),true,(146883/500000)⟩,
    ⟨areaIndex (2,5,8),true,(411939/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(385381/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80459/250000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 2,[16,
    5,
    15,
    62,
    456],⟨areaIndex (2,3,5),true,(191273/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    44,
    458,
    451,
    462],⟨areaIndex (0,5,8),true,(150479/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[383,
    12,
    459,
    446,
    442],⟨areaIndex (0,2,6),true,(57467/500000)⟩⟩,
    .regular ⟨.polynomial 8,[460,
    387,
    441,
    44,
    34],⟨areaIndex (2,8,9),true,(149721/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[59,
    38,
    27,
    412,
    41],⟨areaIndex (4,7,9),true,(63977/500000)⟩⟩,
    .regular ⟨.polynomial 9,[19,
    3,
    18,
    16,
    445],⟨areaIndex (0,3,5),true,(10329/50000)⟩⟩,
    .regular ⟨.polynomial 10,[20,
    7,
    17,
    409,
    446],⟨areaIndex (3,5,7),true,(20719/100000)⟩⟩,
    .regular ⟨.polynomial 41,[457,
    10,
    19,
    406,
    454],⟨areaIndex (4,5,7),true,(93061/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (4,5,7),true,(93061/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(20719/100000)⟩,
    ⟨areaIndex (0,3,5),true,(10329/50000)⟩,
    ⟨areaIndex (4,7,9),true,(63977/500000)⟩,
    ⟨areaIndex (2,8,9),true,(149721/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(57467/500000)⟩,
    ⟨areaIndex (0,5,8),true,(150479/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(191273/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 36,[25,
    3,
    31,
    101,
    41],⟨areaIndex (0,4,9),true,(59783/500000)⟩⟩,
    .regular ⟨.polynomial 11,[21,
    19,
    52,
    453,
    449],⟨areaIndex (0,4,6),true,(43661/250000)⟩⟩,
    .regular ⟨.polynomial 12,[454,
    12,
    20,
    56,
    10],⟨areaIndex (0,5,6),true,(22037/125000)⟩⟩,
    .regular ⟨.polynomial 42,[452,
    395,
    449,
    49,
    42],⟨areaIndex (7,8,9),true,(83571/500000)⟩⟩,
    .regular ⟨.polynomial 37,[39,
    16,
    433,
    426,
    42],⟨areaIndex (1,4,6),true,(701/6250)⟩⟩,
    .regular ⟨.polynomial 38,[40,
    15,
    434,
    426,
    43],⟨areaIndex (1,5,6),true,(125461/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    107,
    36,
    422,
    49],⟨areaIndex (1,4,9),true,(79997/500000)⟩⟩,
    .regular ⟨.polynomial 43,[364,
    40,
    35,
    55,
    47],⟨areaIndex (2,3,6),true,(6621/62500)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,6),true,(6621/62500)⟩,
    ⟨areaIndex (1,4,9),true,(79997/500000)⟩,
    ⟨areaIndex (1,5,6),true,(125461/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(701/6250)⟩,
    ⟨areaIndex (7,8,9),true,(83571/500000)⟩,
    ⟨areaIndex (0,5,6),true,(22037/125000)⟩,
    ⟨areaIndex (0,4,6),true,(43661/250000)⟩,
    ⟨areaIndex (0,4,9),true,(59783/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 13,[365,
    19,
    395,
    55,
    16],⟨areaIndex (2,4,7),true,(32443/250000)⟩⟩,
    .regular ⟨.polynomial 40,[430,
    55,
    366,
    19,
    47],⟨areaIndex (5,6,7),true,(136679/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[58,
    20,
    44,
    0,
    18],⟨areaIndex (3,5,6),true,(164489/1000000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    483] ⟨areaIndex (0,3,9),true,(27297/200000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    51] ⟨areaIndex (0,4,8),true,(71331/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[485,
    453,
    476,
    484,
    12,
    6,
    429],⟨areaIndex (4,6,9),true,(13471/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[481,
    435,
    11,
    19,
    479,
    27],⟨areaIndex (2,6,8),true,(154277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[482,
    436,
    12,
    20,
    37,
    441,
    16],⟨areaIndex (3,6,7),true,(14117/100000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,6,7),true,(14117/100000)⟩,
    ⟨areaIndex (2,6,8),true,(154277/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(13471/125000)⟩,
    ⟨areaIndex (0,4,8),true,(71331/500000)⟩,
    ⟨areaIndex (0,3,9),true,(27297/200000)⟩,
    ⟨areaIndex (3,5,6),true,(164489/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136679/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(32443/250000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[483,
    437,
    13,
    21,
    36,
    7,
    16],⟨areaIndex (4,6,7),true,(142717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[484,
    438,
    14,
    22,
    466,
    404,
    26],⟨areaIndex (6,7,8),true,(126423/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    410,
    464,
    50,
    481,
    477],⟨areaIndex (0,3,9),false,(215453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    411,
    465,
    51,
    21,
    8,
    433],⟨areaIndex (3,5,9),false,(75743/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    412,
    466,
    52,
    42,
    4,
    431],⟨areaIndex (3,7,9),true,(1429/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    413,
    467,
    53,
    40,
    11,
    417],⟨areaIndex (5,7,9),false,(93577/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[61,
    414,
    468,
    54,
    474,
    30],⟨areaIndex (6,7,9),false,(134087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[471,
    5,
    41,
    475,
    471],⟨areaIndex (0,6,8),false,(263097/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,6,8),false,(263097/500000)⟩,
    ⟨areaIndex (6,7,9),false,(134087/500000)⟩,
    ⟨areaIndex (5,7,9),false,(93577/200000)⟩,
    ⟨areaIndex (3,7,9),true,(1429/10000)⟩,
    ⟨areaIndex (3,5,9),false,(75743/250000)⟩,
    ⟨areaIndex (0,3,9),false,(215453/500000)⟩,
    ⟨areaIndex (6,7,8),true,(126423/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142717/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[472,
    6,
    42,
    476,
    488,
    411],⟨areaIndex (2,6,8),false,(103591/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[473,
    7,
    43,
    477,
    483,
    25,
    432],⟨areaIndex (4,5,6),true,(93023/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[474,
    22,
    472,
    57,
    484,
    26,
    433],⟨areaIndex (4,5,9),true,(46503/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[461,
    10,
    457,
    22,
    42,
    443,
    6],⟨areaIndex (3,6,9),true,(849/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[445,
    428,
    438,
    444,
    491,
    26,
    46],⟨areaIndex (0,6,9),true,(6113/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[446,
    429,
    439,
    445,
    51,
    49,
    478],⟨areaIndex (0,7,9),true,(40917/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[447,
    430,
    440,
    446,
    47,
    466,
    44],⟨areaIndex (1,5,9),true,(39877/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[448,
    431,
    441,
    447,
    38,
    454,
    44],⟨areaIndex (2,5,9),true,(169221/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,5,9),true,(169221/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(39877/200000)⟩,
    ⟨areaIndex (0,7,9),true,(40917/100000)⟩,
    ⟨areaIndex (0,6,9),true,(6113/40000)⟩,
    ⟨areaIndex (3,6,9),true,(849/6250)⟩,
    ⟨areaIndex (4,5,9),true,(46503/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93023/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(103591/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[449,
    432,
    442,
    448,
    24,
    454,
    17],⟨areaIndex (2,6,9),true,(53279/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[450,
    433,
    443,
    449,
    22,
    7,
    43],⟨areaIndex (5,6,9),true,(150573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[451,
    434,
    444,
    450,
    35,
    34,
    43],⟨areaIndex (5,7,9),true,(2209/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[437,
    31,
    435,
    38,
    493,
    54,
    41],⟨areaIndex (0,5,9),true,(6991/50000)⟩⟩,
    .regular ⟨.polynomial 18,[499,
    41,
    28],⟨areaIndex (0,2,3),true,(31387/100000)⟩⟩,
    .regular ⟨.polynomial 19,[34,
    42,
    458],⟨areaIndex (0,2,5),true,(38423/100000)⟩⟩,
    .regular ⟨.polynomial 20,[501,
    490,
    22],⟨areaIndex (0,3,7),true,(32717/100000)⟩⟩,
    .regular ⟨.polynomial 21,[485,
    27,
    449],⟨areaIndex (0,3,8),true,(64497/200000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,3,8),true,(64497/200000)⟩,
    ⟨areaIndex (0,3,7),true,(32717/100000)⟩,
    ⟨areaIndex (0,2,5),true,(38423/100000)⟩,
    ⟨areaIndex (0,2,3),true,(31387/100000)⟩,
    ⟨areaIndex (0,5,9),true,(6991/50000)⟩,
    ⟨areaIndex (5,7,9),true,(2209/12500)⟩,
    ⟨areaIndex (5,6,9),true,(150573/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(53279/500000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 22,[38,
    492,
    23],⟨areaIndex (0,4,7),true,(410361/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[38,
    493,
    31],⟨areaIndex (0,5,7),true,(16239/40000)⟩⟩,
    .regular ⟨.polynomial 24,[488,
    13,
    434],⟨areaIndex (0,6,8),true,(13553/40000)⟩⟩,
    .regular ⟨.polynomial 26,[37,
    483,
    32],⟨areaIndex (1,3,5),true,(7659/20000)⟩⟩,
    .regular ⟨.polynomial 28,[484,
    472,
    16],⟨areaIndex (1,3,9),true,(4023/12500)⟩⟩,
    .regular ⟨.polynomial 29,[472,
    14,
    440],⟨areaIndex (1,5,8),true,(77077/200000)⟩⟩,
    .regular ⟨.polynomial 30,[50,
    14,
    441],⟨areaIndex (2,5,8),true,(205971/500000)⟩⟩,
    .regular ⟨.polynomial 31,[447,
    33,
    439],⟨areaIndex (4,6,8),true,(36721/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,6,8),true,(36721/125000)⟩,
    ⟨areaIndex (2,5,8),true,(205971/500000)⟩,
    ⟨areaIndex (1,5,8),true,(77077/200000)⟩,
    ⟨areaIndex (1,3,9),true,(4023/12500)⟩,
    ⟨areaIndex (1,3,5),true,(7659/20000)⟩,
    ⟨areaIndex (0,6,8),true,(13553/40000)⟩,
    ⟨areaIndex (0,5,7),true,(16239/40000)⟩,
    ⟨areaIndex (0,4,7),true,(410361/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 32,[448,
    51,
    44],⟨areaIndex (4,7,8),true,(6064/15625)⟩⟩,
    .regular ⟨.polynomial 33,[444,
    15,
    441],⟨areaIndex (5,6,8),true,(336573/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[445,
    15,
    46],⟨areaIndex (5,7,8),true,(218431/500000)⟩⟩,
    .regular ⟨.polynomial 0,[499,
    503,
    8],⟨areaIndex (6,7,8),false,(88043/200000)⟩⟩,
    .regular ⟨.polynomial 2,[15,
    5,
    14,
    122,
    516],⟨areaIndex (2,3,5),true,(95639/500000)⟩⟩,
    .regular ⟨.polynomial 4,[518,
    464,
    13,
    440,
    501],⟨areaIndex (2,3,8),true,(122963/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    41,
    519,
    512,
    523],⟨areaIndex (0,5,8),true,(75241/500000)⟩⟩,
    .regular ⟨.polynomial 35,[54,
    34,
    25,
    471,
    36],⟨areaIndex (4,7,9),true,(3199/25000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,7,9),true,(3199/25000)⟩,
    ⟨areaIndex (0,5,8),true,(75241/500000)⟩,
    ⟨areaIndex (2,3,8),true,(122963/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(95639/500000)⟩,
    ⟨areaIndex (6,7,8),false,(88043/200000)⟩,
    ⟨areaIndex (5,7,8),true,(218431/500000)⟩,
    ⟨areaIndex (5,6,8),true,(336573/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(6064/15625)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 9,[17,
    1,
    16,
    14,
    504],⟨areaIndex (0,3,5),true,(206589/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[18,
    6,
    15,
    468,
    505],⟨areaIndex (3,5,7),true,(51799/250000)⟩⟩,
    .regular ⟨.polynomial 41,[516,
    9,
    17,
    465,
    513],⟨areaIndex (4,5,7),true,(46533/500000)⟩⟩,
    .regular ⟨.polynomial 36,[23,
    3,
    29,
    32,
    37],⟨areaIndex (0,4,9),true,(119573/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[19,
    17,
    47,
    512,
    508],⟨areaIndex (0,4,6),true,(174657/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[513,
    11,
    18,
    51,
    9],⟨areaIndex (0,5,6),true,(176303/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[511,
    454,
    508,
    44,
    38],⟨areaIndex (7,8,9),true,(167143/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[98,
    15,
    492,
    485,
    38],⟨areaIndex (1,4,6),true,(56081/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,4,6),true,(56081/500000)⟩,
    ⟨areaIndex (7,8,9),true,(167143/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176303/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174657/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119573/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(46533/500000)⟩,
    ⟨areaIndex (3,5,7),true,(51799/250000)⟩,
    ⟨areaIndex (0,3,5),true,(206589/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 38,[99,
    14,
    493,
    485,
    39],⟨areaIndex (1,5,6),true,(15683/125000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    38,
    34,
    481,
    45],⟨areaIndex (1,4,9),true,(160001/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[423,
    38,
    33,
    50,
    43],⟨areaIndex (2,3,6),true,(105941/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[424,
    18,
    454,
    50,
    15],⟨areaIndex (2,4,7),true,(129779/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[489,
    50,
    425,
    18,
    43],⟨areaIndex (5,6,7),true,(68341/500000)⟩⟩,
    .regular ⟨.polynomial 14,[53,
    19,
    103,
    0,
    17],⟨areaIndex (3,5,6),true,(82247/500000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [25,
    542] ⟨areaIndex (0,3,9),true,(68243/500000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    47] ⟨areaIndex (0,4,8),true,(17833/125000)⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,8),true,(17833/125000)⟩,
    ⟨areaIndex (0,3,9),true,(68243/500000)⟩,
    ⟨areaIndex (3,5,6),true,(82247/500000)⟩,
    ⟨areaIndex (5,6,7),true,(68341/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129779/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105941/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(160001/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(15683/125000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[544,
    512,
    535,
    543,
    12,
    6,
    488],⟨areaIndex (4,6,9),true,(10777/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[540,
    494,
    11,
    78,
    34,
    499,
    15],⟨areaIndex (3,6,7),true,(35293/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[541,
    495,
    12,
    79,
    33,
    6,
    15],⟨areaIndex (4,6,7),true,(71363/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[542,
    496,
    13,
    80,
    524,
    462,
    24],⟨areaIndex (6,7,8),true,(252847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[52,
    468,
    522,
    47,
    539,
    535],⟨areaIndex (0,3,9),false,(86181/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[53,
    469,
    523,
    48,
    20,
    7,
    491],⟨areaIndex (3,5,9),false,(37871/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[54,
    470,
    524,
    49,
    39,
    4,
    489],⟨areaIndex (3,7,9),true,(142901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[55,
    471,
    525,
    50,
    37,
    10,
    475],⟨areaIndex (5,7,9),false,(467881/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,7,9),false,(467881/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(142901/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(37871/125000)⟩,
    ⟨areaIndex (0,3,9),false,(86181/200000)⟩,
    ⟨areaIndex (6,7,8),true,(252847/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71363/500000)⟩,
    ⟨areaIndex (3,6,7),true,(35293/250000)⟩,
    ⟨areaIndex (4,6,9),true,(10777/100000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[56,
    472,
    526,
    51,
    532,
    28],⟨areaIndex (6,7,9),false,(268171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[529,
    5,
    38,
    533,
    529],⟨areaIndex (0,6,8),false,(526193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[530,
    6,
    39,
    534,
    546,
    469],⟨areaIndex (2,6,8),false,(414359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[531,
    7,
    40,
    535,
    541,
    24,
    490],⟨areaIndex (4,5,6),true,(3721/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[532,
    21,
    530,
    54,
    532],⟨areaIndex (0,7,9),false,(611897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[533,
    22,
    531,
    55,
    543,
    26,
    492],⟨areaIndex (4,5,9),true,(93007/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[520,
    11,
    516,
    22,
    41,
    502,
    7],⟨areaIndex (3,6,9),true,(135843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[504,
    487,
    497,
    503,
    550,
    26,
    44],⟨areaIndex (0,6,9),true,(38207/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,6,9),true,(38207/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135843/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93007/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(611897/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(3721/40000)⟩,
    ⟨areaIndex (2,6,8),false,(414359/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526193/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(268171/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[505,
    488,
    498,
    504,
    49,
    47,
    537],⟨areaIndex (0,7,9),true,(16367/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[506,
    489,
    499,
    505,
    45,
    525,
    43],⟨areaIndex (1,5,9),true,(49847/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[507,
    490,
    500,
    506,
    37,
    513,
    43],⟨areaIndex (2,5,9),true,(169223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[508,
    491,
    501,
    507,
    24,
    513,
    76],⟨areaIndex (2,6,9),true,(106559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[509,
    492,
    502,
    508,
    22,
    8,
    42],⟨areaIndex (5,6,9),true,(9411/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[510,
    493,
    503,
    509,
    35,
    34,
    42],⟨areaIndex (5,7,9),true,(88363/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[511,
    494,
    504,
    510,
    20,
    19,
    18],⟨areaIndex (6,7,9),true,(80929/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[497,
    32,
    495,
    39,
    553,
    53,
    40],⟨areaIndex (0,5,9),true,(139823/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,5,9),true,(139823/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80929/500000)⟩,
    ⟨areaIndex (5,7,9),true,(88363/500000)⟩,
    ⟨areaIndex (5,6,9),true,(9411/62500)⟩,
    ⟨areaIndex (2,6,9),true,(106559/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(169223/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(49847/250000)⟩,
    ⟨areaIndex (0,7,9),true,(16367/40000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 18,[559,
    101,
    29],⟨areaIndex (0,2,3),true,(2511/8000)⟩⟩,
    .regular ⟨.polynomial 19,[35,
    102,
    518],⟨areaIndex (0,2,5),true,(384237/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[561,
    550,
    24],⟨areaIndex (0,3,7),true,(81793/250000)⟩⟩,
    .regular ⟨.polynomial 21,[545,
    28,
    509],⟨areaIndex (0,3,8),true,(161243/500000)⟩⟩,
    .regular ⟨.polynomial 22,[39,
    552,
    25],⟨areaIndex (0,4,7),true,(410383/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[39,
    553,
    32],⟨areaIndex (0,5,7),true,(81197/200000)⟩⟩,
    .regular ⟨.polynomial 24,[548,
    14,
    494],⟨areaIndex (0,6,8),true,(84707/250000)⟩⟩,
    .regular ⟨.polynomial 25,[138,
    531,
    11],⟨areaIndex (1,2,9),true,(82081/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (1,2,9),true,(82081/250000)⟩,
    ⟨areaIndex (0,6,8),true,(84707/250000)⟩,
    ⟨areaIndex (0,5,7),true,(81197/200000)⟩,
    ⟨areaIndex (0,4,7),true,(410383/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(161243/500000)⟩,
    ⟨areaIndex (0,3,7),true,(81793/250000)⟩,
    ⟨areaIndex (0,2,5),true,(384237/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(2511/8000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 26,[39,
    544,
    34],⟨areaIndex (1,3,5),true,(191479/500000)⟩⟩,
    .regular ⟨.polynomial 28,[545,
    533,
    18],⟨areaIndex (1,3,9),true,(321843/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[533,
    16,
    501],⟨areaIndex (1,5,8),true,(96347/250000)⟩⟩,
    .regular ⟨.polynomial 30,[111,
    16,
    502],⟨areaIndex (2,5,8),true,(51493/125000)⟩⟩,
    .regular ⟨.polynomial 31,[508,
    35,
    500],⟨areaIndex (4,6,8),true,(29377/100000)⟩⟩,
    .regular ⟨.polynomial 32,[509,
    53,
    46],⟨areaIndex (4,7,8),true,(388103/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[505,
    17,
    502],⟨areaIndex (5,6,8),true,(5259/15625)⟩⟩,
    .regular ⟨.polynomial 34,[506,
    17,
    48],⟨areaIndex (5,7,8),true,(436869/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,7,8),true,(436869/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(5259/15625)⟩,
    ⟨areaIndex (4,7,8),true,(388103/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(29377/100000)⟩,
    ⟨areaIndex (2,5,8),true,(51493/125000)⟩,
    ⟨areaIndex (1,5,8),true,(96347/250000)⟩,
    ⟨areaIndex (1,3,9),true,(321843/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(191479/500000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 0,[560,
    564,
    9],⟨areaIndex (6,7,8),false,(110053/250000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    59,
    577],⟨areaIndex (2,3,5),true,(95641/500000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    42,
    579,
    572,
    583],⟨areaIndex (0,5,8),true,(37621/250000)⟩⟩,
    .regular ⟨.polynomial 6,[120,
    7,
    580,
    536,
    582],⟨areaIndex (2,6,8),true,(77139/500000)⟩⟩,
    .regular ⟨.polynomial 8,[581,
    508,
    562,
    0,
    34],⟨areaIndex (2,8,9),true,(74861/500000)⟩⟩,
    .regular ⟨.polynomial 35,[57,
    38,
    28,
    533,
    40],⟨areaIndex (4,7,9),true,(31991/250000)⟩⟩,
    .regular ⟨.polynomial 9,[19,
    3,
    18,
    16,
    566],⟨areaIndex (0,3,5),true,(103297/500000)⟩⟩,
    .regular ⟨.polynomial 10,[20,
    7,
    17,
    530,
    567],⟨areaIndex (3,5,7),true,(207201/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,5,7),true,(207201/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103297/500000)⟩,
    ⟨areaIndex (4,7,9),true,(31991/250000)⟩,
    ⟨areaIndex (2,8,9),true,(74861/500000)⟩,
    ⟨areaIndex (2,6,8),true,(77139/500000)⟩,
    ⟨areaIndex (0,5,8),true,(37621/250000)⟩,
    ⟨areaIndex (2,3,5),true,(95641/500000)⟩,
    ⟨areaIndex (6,7,8),false,(110053/250000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 41,[578,
    10,
    19,
    527,
    575],⟨areaIndex (4,5,7),true,(93069/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    3,
    32,
    35,
    41],⟨areaIndex (0,4,9),true,(59789/500000)⟩⟩,
    .regular ⟨.polynomial 11,[21,
    19,
    50,
    574,
    570],⟨areaIndex (0,4,6),true,(174667/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[575,
    12,
    20,
    54,
    10],⟨areaIndex (0,5,6),true,(44077/250000)⟩⟩,
    .regular ⟨.polynomial 37,[159,
    15,
    553,
    546,
    41],⟨areaIndex (1,4,6),true,(28041/250000)⟩⟩,
    .regular ⟨.polynomial 38,[160,
    14,
    554,
    546,
    42],⟨areaIndex (1,5,6),true,(62733/500000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    40,
    36,
    542,
    48],⟨areaIndex (1,4,9),true,(80003/500000)⟩⟩,
    .regular ⟨.polynomial 43,[484,
    40,
    35,
    53,
    46],⟨areaIndex (2,3,6),true,(13243/125000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,3,6),true,(13243/125000)⟩,
    ⟨areaIndex (1,4,9),true,(80003/500000)⟩,
    ⟨areaIndex (1,5,6),true,(62733/500000)⟩,
    ⟨areaIndex (1,4,6),true,(28041/250000)⟩,
    ⟨areaIndex (0,5,6),true,(44077/250000)⟩,
    ⟨areaIndex (0,4,6),true,(174667/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59789/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93069/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 13,[485,
    18,
    515,
    53,
    15],⟨areaIndex (2,4,7),true,(16223/125000)⟩⟩,
    .regular ⟨.polynomial 40,[550,
    53,
    486,
    18,
    46],⟨areaIndex (5,6,7),true,(27337/200000)⟩⟩,
    .regular ⟨.polynomial 14,[56,
    19,
    164,
    0,
    17],⟨areaIndex (3,5,6),true,(164499/1000000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [25,
    603] ⟨areaIndex (0,3,9),true,(17061/125000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    50] ⟨areaIndex (0,4,8),true,(28533/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[605,
    573,
    596,
    604,
    11,
    6,
    549],⟨areaIndex (4,6,9),true,(26943/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[601,
    555,
    10,
    139,
    35,
    560,
    14],⟨areaIndex (3,6,7),true,(141173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[602,
    556,
    11,
    140,
    34,
    6,
    14],⟨areaIndex (4,6,7),true,(35683/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,7),true,(35683/250000)⟩,
    ⟨areaIndex (3,6,7),true,(141173/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(26943/250000)⟩,
    ⟨areaIndex (0,4,8),true,(28533/200000)⟩,
    ⟨areaIndex (0,3,9),true,(17061/125000)⟩,
    ⟨areaIndex (3,5,6),true,(164499/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(27337/200000)⟩,
    ⟨areaIndex (2,4,7),true,(16223/125000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[603,
    557,
    12,
    141,
    585,
    523,
    24],⟨areaIndex (6,7,8),true,(15803/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[55,
    529,
    583,
    49,
    18,
    6,
    551],⟨areaIndex (3,5,9),false,(151483/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[56,
    530,
    584,
    50,
    39,
    3,
    549],⟨areaIndex (3,7,9),true,(71451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[57,
    531,
    585,
    51,
    37,
    9,
    535],⟨areaIndex (5,7,9),false,(467877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[58,
    532,
    586,
    52,
    592,
    27],⟨areaIndex (6,7,9),false,(33521/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[589,
    4,
    38,
    593,
    589],⟨areaIndex (0,6,8),false,(32887/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[590,
    5,
    39,
    594,
    606,
    529],⟨areaIndex (2,6,8),false,(103589/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[591,
    6,
    40,
    595,
    601,
    22,
    550],⟨areaIndex (4,5,6),true,(46513/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,5,6),true,(46513/500000)⟩,
    ⟨areaIndex (2,6,8),false,(103589/250000)⟩,
    ⟨areaIndex (0,6,8),false,(32887/62500)⟩,
    ⟨areaIndex (6,7,9),false,(33521/125000)⟩,
    ⟨areaIndex (5,7,9),false,(467877/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(71451/500000)⟩,
    ⟨areaIndex (3,5,9),false,(151483/500000)⟩,
    ⟨areaIndex (6,7,8),true,(15803/62500)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[59,
    49,
    56,
    596,
    617,
    588,
    40],⟨areaIndex (1,2,6),true,(64383/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[590,
    566,
    19,
    0,
    161,
    91,
    560],⟨areaIndex (3,6,8),true,(182167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[580,
    10,
    576,
    21,
    40,
    562,
    7],⟨areaIndex (3,6,9),true,(27169/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[564,
    547,
    557,
    563,
    610,
    24,
    44],⟨areaIndex (0,6,9),true,(152831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[565,
    548,
    558,
    564,
    49,
    47,
    597],⟨areaIndex (0,7,9),true,(409181/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[566,
    549,
    559,
    565,
    44,
    585,
    42],⟨areaIndex (1,5,9),true,(19939/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[567,
    550,
    560,
    566,
    36,
    573,
    42],⟨areaIndex (2,5,9),true,(21153/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[568,
    551,
    561,
    567,
    20,
    7,
    40],⟨areaIndex (5,6,9),true,(75289/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (5,6,9),true,(75289/500000)⟩,
    ⟨areaIndex (2,5,9),true,(21153/125000)⟩,
    ⟨areaIndex (1,5,9),true,(19939/100000)⟩,
    ⟨areaIndex (0,7,9),true,(409181/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152831/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(27169/200000)⟩,
    ⟨areaIndex (3,6,8),true,(182167/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(64383/500000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[569,
    552,
    562,
    568,
    32,
    31,
    40],⟨areaIndex (5,7,9),true,(17673/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[555,
    90,
    553,
    35,
    611,
    51,
    38],⟨areaIndex (0,5,9),true,(5593/40000)⟩⟩,
    .regular ⟨.polynomial 18,[617,
    159,
    26],⟨areaIndex (0,2,3),true,(156939/500000)⟩⟩,
    .regular ⟨.polynomial 19,[31,
    160,
    576],⟨areaIndex (0,2,5),true,(192121/500000)⟩⟩,
    .regular ⟨.polynomial 20,[619,
    608,
    21],⟨areaIndex (0,3,7),true,(327173/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[603,
    25,
    567],⟨areaIndex (0,3,8),true,(40311/125000)⟩⟩,
    .regular ⟨.polynomial 22,[35,
    610,
    22],⟨areaIndex (0,4,7),true,(410399/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[35,
    611,
    29],⟨areaIndex (0,5,7),true,(405993/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,5,7),true,(405993/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410399/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(40311/125000)⟩,
    ⟨areaIndex (0,3,7),true,(327173/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(192121/500000)⟩,
    ⟨areaIndex (0,2,3),true,(156939/500000)⟩,
    ⟨areaIndex (0,5,9),true,(5593/40000)⟩,
    ⟨areaIndex (5,7,9),true,(17673/100000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 24,[606,
    12,
    552],⟨areaIndex (0,6,8),true,(338831/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[35,
    601,
    30],⟨areaIndex (1,3,5),true,(76593/200000)⟩⟩,
    .regular ⟨.polynomial 27,[602,
    591,
    16],⟨areaIndex (1,3,8),true,(368167/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[603,
    591,
    16],⟨areaIndex (1,3,9),true,(64369/200000)⟩⟩,
    .regular ⟨.polynomial 29,[591,
    14,
    559],⟨areaIndex (1,5,8),true,(38539/100000)⟩⟩,
    .regular ⟨.polynomial 30,[48,
    14,
    560],⟨areaIndex (2,5,8),true,(205973/500000)⟩⟩,
    .regular ⟨.polynomial 31,[566,
    32,
    558],⟨areaIndex (4,6,8),true,(73443/250000)⟩⟩,
    .regular ⟨.polynomial 32,[567,
    49,
    104],⟨areaIndex (4,7,8),true,(388107/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (4,7,8),true,(388107/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(73443/250000)⟩,
    ⟨areaIndex (2,5,8),true,(205973/500000)⟩,
    ⟨areaIndex (1,5,8),true,(38539/100000)⟩,
    ⟨areaIndex (1,3,9),true,(64369/200000)⟩,
    ⟨areaIndex (1,3,8),true,(368167/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(76593/200000)⟩,
    ⟨areaIndex (0,6,8),true,(338831/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 33,[563,
    16,
    560],⟨areaIndex (5,6,8),true,(168289/500000)⟩⟩,
    .regular ⟨.polynomial 34,[564,
    16,
    106],⟨areaIndex (5,7,8),true,(436873/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[618,
    622,
    9],⟨areaIndex (6,7,8),false,(440209/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    117,
    635],⟨areaIndex (2,3,5),true,(38257/200000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    39,
    637,
    630,
    641],⟨areaIndex (0,5,8),true,(75243/500000)⟩⟩,
    .regular ⟨.polynomial 7,[562,
    12,
    638,
    625,
    621],⟨areaIndex (0,2,6),true,(22987/200000)⟩⟩,
    .regular ⟨.polynomial 35,[52,
    35,
    25,
    590,
    97],⟨areaIndex (4,7,9),true,(127967/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[18,
    5,
    15,
    586,
    623],⟨areaIndex (3,5,7),true,(51801/250000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,5,7),true,(51801/250000)⟩,
    ⟨areaIndex (4,7,9),true,(127967/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(22987/200000)⟩,
    ⟨areaIndex (0,5,8),true,(75243/500000)⟩,
    ⟨areaIndex (2,3,5),true,(38257/200000)⟩,
    ⟨areaIndex (6,7,8),false,(440209/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436873/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(168289/500000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 41,[634,
    8,
    17,
    583,
    631],⟨areaIndex (4,5,7),true,(93071/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[23,
    2,
    28,
    91,
    37],⟨areaIndex (0,4,9),true,(59791/500000)⟩⟩,
    .regular ⟨.polynomial 11,[19,
    17,
    45,
    630,
    626],⟨areaIndex (0,4,6),true,(6987/40000)⟩⟩,
    .regular ⟨.polynomial 12,[631,
    10,
    18,
    49,
    8],⟨areaIndex (0,5,6),true,(176313/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[629,
    572,
    626,
    43,
    38],⟨areaIndex (7,8,9),true,(20893/125000)⟩⟩,
    .regular ⟨.polynomial 37,[36,
    14,
    610,
    603,
    38],⟨areaIndex (1,4,6),true,(56083/500000)⟩⟩,
    .regular ⟨.polynomial 38,[37,
    13,
    611,
    603,
    39],⟨areaIndex (1,5,6),true,(31367/250000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    97,
    33,
    599,
    45],⟨areaIndex (1,4,9),true,(20001/125000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,4,9),true,(20001/125000)⟩,
    ⟨areaIndex (1,5,6),true,(31367/250000)⟩,
    ⟨areaIndex (1,4,6),true,(56083/500000)⟩,
    ⟨areaIndex (7,8,9),true,(20893/125000)⟩,
    ⟨areaIndex (0,5,6),true,(176313/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(6987/40000)⟩,
    ⟨areaIndex (0,4,9),true,(59791/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93071/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 43,[541,
    37,
    92,
    49,
    43],⟨areaIndex (2,3,6),true,(105947/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[542,
    17,
    572,
    49,
    14],⟨areaIndex (2,4,7),true,(129787/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[607,
    49,
    543,
    17,
    43],⟨areaIndex (5,6,7),true,(136687/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[52,
    18,
    41,
    0,
    16],⟨areaIndex (3,5,6),true,(82251/500000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    46] ⟨areaIndex (0,4,8),true,(71333/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[661,
    629,
    652,
    660,
    11,
    5,
    605],⟨areaIndex (4,6,9),true,(107773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[657,
    611,
    10,
    16,
    31,
    4,
    13],⟨areaIndex (4,6,7),true,(8921/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[658,
    612,
    11,
    17,
    640,
    578,
    21],⟨areaIndex (6,7,8),true,(252849/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (6,7,8),true,(252849/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(8921/62500)⟩,
    ⟨areaIndex (4,6,9),true,(107773/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71333/500000)⟩,
    ⟨areaIndex (3,5,6),true,(82251/500000)⟩,
    ⟨areaIndex (5,6,7),true,(136687/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129787/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105947/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[50,
    584,
    638,
    44,
    655,
    651],⟨areaIndex (0,3,9),false,(53863/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[51,
    585,
    639,
    45,
    33,
    6,
    589],⟨areaIndex (5,7,9),false,(3743/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[642,
    2,
    33,
    646,
    642],⟨areaIndex (0,6,8),false,(526191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[643,
    3,
    34,
    647,
    659,
    582],⟨areaIndex (2,6,8),false,(25897/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[644,
    4,
    35,
    648,
    654,
    19,
    603],⟨areaIndex (4,5,6),true,(93027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[631,
    6,
    627,
    15,
    33,
    613,
    58],⟨areaIndex (3,6,9),true,(135847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[615,
    598,
    608,
    614,
    661,
    19,
    37],⟨areaIndex (0,6,9),true,(152833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[616,
    599,
    609,
    615,
    42,
    40,
    648],⟨areaIndex (0,7,9),true,(12787/31250)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,7,9),true,(12787/31250)⟩,
    ⟨areaIndex (0,6,9),true,(152833/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135847/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93027/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(25897/62500)⟩,
    ⟨areaIndex (0,6,8),false,(526191/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(3743/8000)⟩,
    ⟨areaIndex (0,3,9),false,(53863/125000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[617,
    600,
    610,
    616,
    38,
    636,
    35],⟨areaIndex (1,5,9),true,(6231/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[618,
    601,
    611,
    617,
    29,
    624,
    35],⟨areaIndex (2,5,9),true,(6769/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[619,
    602,
    612,
    618,
    17,
    624,
    86],⟨areaIndex (2,6,9),true,(333/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[620,
    603,
    613,
    619,
    15,
    6,
    34],⟨areaIndex (5,6,9),true,(7529/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[621,
    604,
    614,
    620,
    28,
    27,
    34],⟨areaIndex (5,7,9),true,(44183/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[607,
    24,
    605,
    30,
    663,
    45,
    32],⟨areaIndex (0,5,9),true,(69913/500000)⟩⟩,
    .regular ⟨.polynomial 18,[669,
    32,
    21],⟨areaIndex (0,2,3),true,(156941/500000)⟩⟩,
    .regular ⟨.polynomial 19,[27,
    33,
    628],⟨areaIndex (0,2,5),true,(48031/125000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,2,5),true,(48031/125000)⟩,
    ⟨areaIndex (0,2,3),true,(156941/500000)⟩,
    ⟨areaIndex (0,5,9),true,(69913/500000)⟩,
    ⟨areaIndex (5,7,9),true,(44183/250000)⟩,
    ⟨areaIndex (5,6,9),true,(7529/50000)⟩,
    ⟨areaIndex (2,6,9),true,(333/3125)⟩,
    ⟨areaIndex (2,5,9),true,(6769/40000)⟩,
    ⟨areaIndex (1,5,9),true,(6231/31250)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 22,[29,
    660,
    17],⟨areaIndex (0,4,7),true,(410411/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[29,
    661,
    22],⟨areaIndex (0,5,7),true,(203/500)⟩⟩,
    .regular ⟨.polynomial 24,[656,
    11,
    602],⟨areaIndex (0,6,8),true,(338833/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[28,
    651,
    23],⟨areaIndex (1,3,5),true,(38297/100000)⟩⟩,
    .regular ⟨.polynomial 28,[652,
    640,
    14],⟨areaIndex (1,3,9),true,(321847/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[640,
    12,
    608],⟨areaIndex (1,5,8),true,(24087/62500)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    12,
    609],⟨areaIndex (2,5,8),true,(411947/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[615,
    25,
    607],⟨areaIndex (4,6,8),true,(293773/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (4,6,8),true,(293773/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411947/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(24087/62500)⟩,
    ⟨areaIndex (1,3,9),true,(321847/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(38297/100000)⟩,
    ⟨areaIndex (0,6,8),true,(338833/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(203/500)⟩,
    ⟨areaIndex (0,4,7),true,(410411/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 32,[616,
    41,
    35],⟨areaIndex (4,7,8),true,(388111/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[612,
    13,
    609],⟨areaIndex (5,6,8),true,(16829/50000)⟩⟩,
    .regular ⟨.polynomial 34,[613,
    13,
    37],⟨areaIndex (5,7,8),true,(109219/250000)⟩⟩,
    .regular ⟨.polynomial 0,[667,
    671,
    8],⟨areaIndex (6,7,8),false,(440207/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    5,
    12,
    166,
    684],⟨areaIndex (2,3,5),true,(23911/125000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    32,
    686,
    679,
    690],⟨areaIndex (0,5,8),true,(150487/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[48,
    7,
    687,
    643,
    689],⟨areaIndex (2,6,8),true,(154279/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[688,
    615,
    669,
    0,
    28],⟨areaIndex (2,8,9),true,(149723/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,8,9),true,(149723/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(154279/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150487/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(23911/125000)⟩,
    ⟨areaIndex (6,7,8),false,(440207/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(109219/250000)⟩,
    ⟨areaIndex (5,6,8),true,(16829/50000)⟩,
    ⟨areaIndex (4,7,8),true,(388111/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 35,[46,
    85,
    24,
    640,
    31],⟨areaIndex (4,7,9),true,(127969/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[68,
    3,
    67,
    15,
    673],⟨areaIndex (0,3,5),true,(103301/500000)⟩⟩,
    .regular ⟨.polynomial 10,[69,
    7,
    16,
    637,
    674],⟨areaIndex (3,5,7),true,(103603/500000)⟩⟩,
    .regular ⟨.polynomial 41,[685,
    10,
    18,
    634,
    682],⟨areaIndex (4,5,7),true,(93073/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[22,
    3,
    28,
    142,
    34],⟨areaIndex (0,4,9),true,(3737/31250)⟩⟩,
    .regular ⟨.polynomial 12,[681,
    11,
    18,
    42,
    9],⟨areaIndex (0,5,6),true,(176317/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[85,
    14,
    659,
    652,
    34],⟨areaIndex (1,4,6),true,(112167/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[86,
    13,
    660,
    652,
    35],⟨areaIndex (1,5,6),true,(12547/100000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,5,6),true,(12547/100000)⟩,
    ⟨areaIndex (1,4,6),true,(112167/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176317/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(3737/31250)⟩,
    ⟨areaIndex (4,5,7),true,(93073/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103603/500000)⟩,
    ⟨areaIndex (0,3,5),true,(103301/500000)⟩,
    ⟨areaIndex (4,7,9),true,(127969/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 13,[589,
    15,
    619,
    41,
    12],⟨areaIndex (2,4,7),true,(12979/100000)⟩⟩,
    .regular ⟨.polynomial 40,[654,
    41,
    590,
    15,
    37],⟨areaIndex (5,6,7),true,(136689/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[99,
    16,
    88,
    0,
    14],⟨areaIndex (3,5,6),true,(20563/125000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    707] ⟨areaIndex (0,3,9),true,(136489/1000000)⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    41] ⟨areaIndex (0,4,8),true,(142667/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[704,
    658,
    7,
    63,
    80,
    663,
    10],⟨areaIndex (3,6,7),true,(70587/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[705,
    659,
    8,
    64,
    29,
    5,
    10],⟨areaIndex (4,6,7),true,(7137/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[706,
    660,
    9,
    65,
    688,
    626,
    20],⟨areaIndex (6,7,8),true,(5057/20000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (6,7,8),true,(5057/20000)⟩,
    ⟨areaIndex (4,6,7),true,(7137/50000)⟩,
    ⟨areaIndex (3,6,7),true,(70587/500000)⟩,
    ⟨areaIndex (0,4,8),true,(142667/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(136489/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(20563/125000)⟩,
    ⟨areaIndex (5,6,7),true,(136689/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(12979/100000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[45,
    632,
    686,
    41,
    14,
    5,
    654],⟨areaIndex (3,5,9),false,(302963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[46,
    633,
    687,
    42,
    31,
    7,
    637],⟨areaIndex (5,7,9),false,(467873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[47,
    634,
    688,
    43,
    694,
    22],⟨areaIndex (6,7,9),false,(67041/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[691,
    3,
    32,
    695,
    34,
    6],⟨areaIndex (0,4,6),true,(174681/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[692,
    4,
    33,
    696,
    692],⟨areaIndex (0,6,8),false,(52619/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[693,
    5,
    34,
    697,
    709,
    632],⟨areaIndex (2,6,8),false,(414349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[694,
    6,
    35,
    698,
    704,
    18,
    653],⟨areaIndex (4,5,6),true,(23257/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[681,
    8,
    677,
    16,
    34,
    663,
    108],⟨areaIndex (3,6,9),true,(16981/125000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (3,6,9),true,(16981/125000)⟩,
    ⟨areaIndex (4,5,6),true,(23257/250000)⟩,
    ⟨areaIndex (2,6,8),false,(414349/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(52619/100000)⟩,
    ⟨areaIndex (0,4,6),true,(174681/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(67041/250000)⟩,
    ⟨areaIndex (5,7,9),false,(467873/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(302963/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[665,
    648,
    658,
    664,
    711,
    4,
    37],⟨areaIndex (0,6,9),true,(76417/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[666,
    649,
    659,
    665,
    92,
    40,
    698],⟨areaIndex (0,7,9),true,(204593/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[667,
    650,
    660,
    666,
    38,
    686,
    36],⟨areaIndex (1,5,9),true,(199393/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[668,
    651,
    661,
    667,
    30,
    674,
    36],⟨areaIndex (2,5,9),true,(84613/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[669,
    652,
    662,
    668,
    17,
    5,
    34],⟨areaIndex (5,6,9),true,(150581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[670,
    653,
    663,
    669,
    26,
    25,
    34],⟨areaIndex (5,7,9),true,(88367/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[656,
    73,
    654,
    29,
    712,
    44,
    32],⟨areaIndex (0,5,9),true,(34957/250000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    81,
    676],⟨areaIndex (0,2,5),true,(96063/250000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,2,5),true,(96063/250000)⟩,
    ⟨areaIndex (0,5,9),true,(34957/250000)⟩,
    ⟨areaIndex (5,7,9),true,(88367/500000)⟩,
    ⟨areaIndex (5,6,9),true,(150581/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84613/500000)⟩,
    ⟨areaIndex (1,5,9),true,(199393/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(204593/500000)⟩,
    ⟨areaIndex (0,6,9),true,(76417/500000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 20,[719,
    708,
    18],⟨areaIndex (0,3,7),true,(163587/500000)⟩⟩,
    .regular ⟨.polynomial 21,[703,
    21,
    667],⟨areaIndex (0,3,8),true,(322489/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[14,
    710,
    19],⟨areaIndex (0,4,7),true,(410421/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[29,
    711,
    25],⟨areaIndex (0,5,7),true,(203003/500000)⟩⟩,
    .regular ⟨.polynomial 24,[706,
    11,
    652],⟨areaIndex (0,6,8),true,(169417/500000)⟩⟩,
    .regular ⟨.polynomial 26,[29,
    701,
    26],⟨areaIndex (1,3,5),true,(191487/500000)⟩⟩,
    .regular ⟨.polynomial 28,[702,
    690,
    14],⟨areaIndex (1,3,9),true,(40231/125000)⟩⟩,
    .regular ⟨.polynomial 29,[690,
    12,
    658],⟨areaIndex (1,5,8),true,(385393/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (1,5,8),true,(385393/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(40231/125000)⟩,
    ⟨areaIndex (1,3,5),true,(191487/500000)⟩,
    ⟨areaIndex (0,6,8),true,(169417/500000)⟩,
    ⟨areaIndex (0,5,7),true,(203003/500000)⟩,
    ⟨areaIndex (0,4,7),true,(410421/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(322489/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(163587/500000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 30,[40,
    12,
    659],⟨areaIndex (2,5,8),true,(411949/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[665,
    40,
    84],⟨areaIndex (4,7,8),true,(388113/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[661,
    13,
    658],⟨areaIndex (5,6,8),true,(336581/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[662,
    13,
    86],⟨areaIndex (5,7,8),true,(218439/500000)⟩⟩,
    .regular ⟨.polynomial 0,[716,
    720,
    7],⟨areaIndex (6,7,8),false,(220103/500000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    32,
    734,
    727,
    738],⟨areaIndex (0,5,8),true,(150489/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    131,
    20,
    686,
    77],⟨areaIndex (4,7,9),true,(12797/100000)⟩⟩,
    .regular ⟨.polynomial 9,[14,
    1,
    13,
    11,
    719],⟨areaIndex (0,3,5),true,(41321/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,3,5),true,(41321/200000)⟩,
    ⟨areaIndex (4,7,9),true,(12797/100000)⟩,
    ⟨areaIndex (0,5,8),true,(150489/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(220103/500000)⟩,
    ⟨areaIndex (5,7,8),true,(218439/500000)⟩,
    ⟨areaIndex (5,6,8),true,(336581/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388113/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411949/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 10,[15,
    4,
    12,
    683,
    720],⟨areaIndex (3,5,7),true,(25901/125000)⟩⟩,
    .regular ⟨.polynomial 41,[731,
    7,
    14,
    680,
    728],⟨areaIndex (4,5,7),true,(3723/40000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    3,
    24,
    188,
    32],⟨areaIndex (0,4,9),true,(23917/200000)⟩⟩,
    .regular ⟨.polynomial 11,[16,
    14,
    38,
    727,
    723],⟨areaIndex (0,4,6),true,(34937/200000)⟩⟩,
    .regular ⟨.polynomial 12,[728,
    9,
    15,
    42,
    7],⟨areaIndex (0,5,6),true,(176319/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[726,
    669,
    723,
    37,
    32],⟨areaIndex (7,8,9),true,(33429/200000)⟩⟩,
    .regular ⟨.polynomial 37,[133,
    62,
    707,
    700,
    32],⟨areaIndex (1,4,6),true,(14021/125000)⟩⟩,
    .regular ⟨.polynomial 38,[134,
    12,
    708,
    700,
    33],⟨areaIndex (1,5,6),true,(125471/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (1,5,6),true,(125471/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(14021/125000)⟩,
    ⟨areaIndex (7,8,9),true,(33429/200000)⟩,
    ⟨areaIndex (0,5,6),true,(176319/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34937/200000)⟩,
    ⟨areaIndex (0,4,9),true,(23917/200000)⟩,
    ⟨areaIndex (4,5,7),true,(3723/40000)⟩,
    ⟨areaIndex (3,5,7),true,(25901/125000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 39,[17,
    194,
    29,
    696,
    39],⟨areaIndex (1,4,9),true,(160011/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[638,
    33,
    78,
    43,
    38],⟨areaIndex (2,3,6),true,(2119/20000)⟩⟩,
    .regular ⟨.polynomial 13,[639,
    16,
    669,
    43,
    13],⟨areaIndex (2,4,7),true,(2028/15625)⟩⟩,
    .regular ⟨.polynomial 40,[704,
    43,
    640,
    16,
    37],⟨areaIndex (5,6,7),true,(13669/100000)⟩⟩,
    .regular ⟨.polynomial 14,[46,
    17,
    138,
    0,
    15],⟨areaIndex (3,5,6),true,(82253/500000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [69,
    40] ⟨areaIndex (0,4,8),true,(35667/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[758,
    726,
    749,
    757,
    11,
    5,
    702],⟨areaIndex (4,6,9),true,(53887/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[754,
    708,
    10,
    113,
    28,
    4,
    13],⟨areaIndex (4,6,7),true,(142743/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (4,6,7),true,(142743/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(53887/500000)⟩,
    ⟨areaIndex (0,4,8),true,(35667/250000)⟩,
    ⟨areaIndex (3,5,6),true,(82253/500000)⟩,
    ⟨areaIndex (5,6,7),true,(13669/100000)⟩,
    ⟨areaIndex (2,4,7),true,(2028/15625)⟩,
    ⟨areaIndex (2,3,6),true,(2119/20000)⟩,
    ⟨areaIndex (1,4,9),true,(160011/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[43,
    680,
    734,
    39,
    751,
    747],⟨areaIndex (0,3,9),false,(430903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[44,
    681,
    735,
    40,
    17,
    4,
    703],⟨areaIndex (3,5,9),false,(302961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[45,
    682,
    736,
    41,
    30,
    6,
    686],⟨areaIndex (5,7,9),false,(467871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[739,
    51,
    30,
    743,
    755,
    678],⟨areaIndex (2,6,8),false,(103587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[740,
    52,
    31,
    744,
    750,
    18,
    699],⟨areaIndex (4,5,6),true,(93029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[727,
    5,
    723,
    14,
    30,
    709,
    154],⟨areaIndex (3,6,9),true,(135849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[711,
    694,
    704,
    710,
    757,
    18,
    33],⟨areaIndex (0,6,9),true,(30567/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[712,
    695,
    705,
    711,
    38,
    36,
    744],⟨areaIndex (0,7,9),true,(409189/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,7,9),true,(409189/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(30567/200000)⟩,
    ⟨areaIndex (3,6,9),true,(135849/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93029/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(103587/250000)⟩,
    ⟨areaIndex (5,7,9),false,(467871/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(302961/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(430903/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[713,
    696,
    706,
    712,
    34,
    732,
    32],⟨areaIndex (1,5,9),true,(99697/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[714,
    697,
    707,
    713,
    15,
    719,
    74],⟨areaIndex (2,6,9),true,(106561/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[715,
    698,
    708,
    714,
    13,
    5,
    31],⟨areaIndex (5,6,9),true,(75291/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[716,
    699,
    709,
    715,
    26,
    25,
    31],⟨areaIndex (5,7,9),true,(5523/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[702,
    22,
    700,
    29,
    758,
    40,
    30],⟨areaIndex (0,5,9),true,(139829/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[764,
    127,
    19],⟨areaIndex (0,2,3),true,(62777/200000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    128,
    723],⟨areaIndex (0,2,5),true,(192127/500000)⟩⟩,
    .regular ⟨.polynomial 22,[27,
    755,
    15],⟨areaIndex (0,4,7),true,(102607/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (0,4,7),true,(102607/250000)⟩,
    ⟨areaIndex (0,2,5),true,(192127/500000)⟩,
    ⟨areaIndex (0,2,3),true,(62777/200000)⟩,
    ⟨areaIndex (0,5,9),true,(139829/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(5523/31250)⟩,
    ⟨areaIndex (5,6,9),true,(75291/500000)⟩,
    ⟨areaIndex (2,6,9),true,(106561/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99697/500000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 23,[27,
    756,
    20],⟨areaIndex (0,5,7),true,(406009/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[751,
    10,
    697],⟨areaIndex (0,6,8),true,(67767/200000)⟩⟩,
    .regular ⟨.polynomial 26,[26,
    746,
    21],⟨areaIndex (1,3,5),true,(382977/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[747,
    735,
    13],⟨areaIndex (1,3,9),true,(321849/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[735,
    11,
    703],⟨areaIndex (1,5,8),true,(192697/500000)⟩⟩,
    .regular ⟨.polynomial 31,[709,
    22,
    701],⟨areaIndex (4,6,8),true,(146887/500000)⟩⟩,
    .regular ⟨.polynomial 32,[710,
    39,
    32],⟨areaIndex (4,7,8),true,(77623/200000)⟩⟩,
    .regular ⟨.polynomial 33,[706,
    12,
    703],⟨areaIndex (5,6,8),true,(168291/500000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (5,6,8),true,(168291/500000)⟩,
    ⟨areaIndex (4,7,8),true,(77623/200000)⟩,
    ⟨areaIndex (4,6,8),true,(146887/500000)⟩,
    ⟨areaIndex (1,5,8),true,(192697/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321849/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(382977/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(67767/200000)⟩,
    ⟨areaIndex (0,5,7),true,(406009/1000000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 34,[707,
    12,
    34],⟨areaIndex (5,7,8),true,(436881/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[761,
    765,
    7],⟨areaIndex (6,7,8),false,(88041/200000)⟩⟩,
    .regular ⟨.polynomial 2,[12,
    49,
    11,
    260,
    778],⟨areaIndex (2,3,5),true,(191291/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[40,
    176,
    19,
    731,
    26],⟨areaIndex (4,7,9),true,(127971/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[59,
    3,
    11,
    727,
    764],⟨areaIndex (3,5,7),true,(207209/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[775,
    6,
    13,
    724,
    772],⟨areaIndex (4,5,7),true,(23269/250000)⟩⟩,
    .regular ⟨.polynomial 36,[17,
    2,
    22,
    232,
    27],⟨areaIndex (0,4,9),true,(119587/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[15,
    13,
    33,
    771,
    767],⟨areaIndex (0,4,6),true,(5459/31250)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,4,6),true,(5459/31250)⟩,
    ⟨areaIndex (0,4,9),true,(119587/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(23269/250000)⟩,
    ⟨areaIndex (3,5,7),true,(207209/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(127971/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(191291/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(88041/200000)⟩,
    ⟨areaIndex (5,7,8),true,(436881/1000000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 12,[772,
    8,
    14,
    36,
    6],⟨areaIndex (0,5,6),true,(176321/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[176,
    11,
    750,
    743,
    29],⟨areaIndex (1,4,6),true,(112169/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[177,
    10,
    751,
    743,
    30],⟨areaIndex (1,5,6),true,(3921/31250)⟩⟩,
    .regular ⟨.polynomial 13,[680,
    12,
    710,
    35,
    9],⟨areaIndex (2,4,7),true,(64897/500000)⟩⟩,
    .regular ⟨.polynomial 40,[745,
    84,
    681,
    12,
    32],⟨areaIndex (5,6,7),true,(136691/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[87,
    13,
    179,
    0,
    11],⟨areaIndex (3,5,6),true,(164507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[793,
    747,
    5,
    152,
    22,
    2,
    8],⟨areaIndex (4,6,7),true,(28549/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[794,
    748,
    6,
    153,
    776,
    714,
    14],⟨areaIndex (6,7,8),true,(252851/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (6,7,8),true,(252851/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(28549/200000)⟩,
    ⟨areaIndex (3,5,6),true,(164507/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136691/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64897/500000)⟩,
    ⟨areaIndex (1,5,6),true,(3921/31250)⟩,
    ⟨areaIndex (1,4,6),true,(112169/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176321/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[83,
    720,
    774,
    33,
    23,
    3,
    724],⟨areaIndex (5,7,9),false,(46787/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[777,
    1,
    23,
    781,
    777],⟨areaIndex (0,6,8),false,(526189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[778,
    2,
    24,
    782,
    794,
    717],⟨areaIndex (2,6,8),false,(414347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[779,
    53,
    777,
    35,
    789,
    13,
    738],⟨areaIndex (4,5,9),true,(5813/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[766,
    5,
    762,
    10,
    24,
    748,
    193],⟨areaIndex (3,6,9),true,(2717/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[750,
    733,
    743,
    749,
    796,
    13,
    27],⟨areaIndex (0,6,9),true,(38209/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[751,
    734,
    744,
    750,
    77,
    30,
    783],⟨areaIndex (0,7,9),true,(40919/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[752,
    735,
    745,
    751,
    28,
    771,
    26],⟨areaIndex (1,5,9),true,(39879/200000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (1,5,9),true,(39879/200000)⟩,
    ⟨areaIndex (0,7,9),true,(40919/100000)⟩,
    ⟨areaIndex (0,6,9),true,(38209/250000)⟩,
    ⟨areaIndex (3,6,9),true,(2717/20000)⟩,
    ⟨areaIndex (4,5,9),true,(5813/62500)⟩,
    ⟨areaIndex (2,6,8),false,(414347/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526189/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(46787/100000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[753,
    736,
    746,
    752,
    21,
    759,
    71],⟨areaIndex (2,5,9),true,(169227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[754,
    737,
    747,
    753,
    11,
    44,
    25],⟨areaIndex (5,6,9),true,(150583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[755,
    738,
    748,
    754,
    21,
    20,
    25],⟨areaIndex (5,7,9),true,(88369/500000)⟩⟩,
    .regular ⟨.polynomial 19,[18,
    165,
    760],⟨areaIndex (0,2,5),true,(6004/15625)⟩⟩,
    .regular ⟨.polynomial 22,[20,
    792,
    13],⟨areaIndex (0,4,7),true,(410433/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    793,
    16],⟨areaIndex (0,5,7),true,(101503/250000)⟩⟩,
    .regular ⟨.polynomial 24,[788,
    8,
    734],⟨areaIndex (0,6,8),true,(84709/250000)⟩⟩,
    .regular ⟨.polynomial 26,[20,
    783,
    17],⟨areaIndex (1,3,5),true,(382979/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (1,3,5),true,(382979/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84709/250000)⟩,
    ⟨areaIndex (0,5,7),true,(101503/250000)⟩,
    ⟨areaIndex (0,4,7),true,(410433/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(6004/15625)⟩,
    ⟨areaIndex (5,7,9),true,(88369/500000)⟩,
    ⟨areaIndex (5,6,9),true,(150583/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(169227/1000000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 28,[784,
    772,
    11],⟨areaIndex (1,3,9),true,(6437/20000)⟩⟩,
    .regular ⟨.polynomial 29,[772,
    9,
    740],⟨areaIndex (1,5,8),true,(77079/200000)⟩⟩,
    .regular ⟨.polynomial 30,[122,
    9,
    741],⟨areaIndex (2,5,8),true,(8239/20000)⟩⟩,
    .regular ⟨.polynomial 32,[747,
    31,
    69],⟨areaIndex (4,7,8),true,(97029/250000)⟩⟩,
    .regular ⟨.polynomial 33,[743,
    10,
    740],⟨areaIndex (5,6,8),true,(336583/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[744,
    10,
    71],⟨areaIndex (5,7,8),true,(436883/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[798,
    802,
    7],⟨areaIndex (6,7,8),false,(110051/250000)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    65,
    816,
    809,
    820],⟨areaIndex (0,5,8),true,(15049/100000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (0,5,8),true,(15049/100000)⟩,
    ⟨areaIndex (6,7,8),false,(110051/250000)⟩,
    ⟨areaIndex (5,7,8),true,(436883/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336583/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(97029/250000)⟩,
    ⟨areaIndex (2,5,8),true,(8239/20000)⟩,
    ⟨areaIndex (1,5,8),true,(77079/200000)⟩,
    ⟨areaIndex (1,3,9),true,(6437/20000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 35,[33,
    213,
    17,
    768,
    63],⟨areaIndex (4,7,9),true,(31993/250000)⟩⟩,
    .regular ⟨.polynomial 10,[96,
    3,
    11,
    764,
    801],⟨areaIndex (3,5,7),true,(20721/100000)⟩⟩,
    .regular ⟨.polynomial 36,[53,
    1,
    19,
    22,
    25],⟨areaIndex (0,4,9),true,(119589/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[14,
    12,
    69,
    807,
    803],⟨areaIndex (0,4,6),true,(174691/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[808,
    7,
    13,
    31,
    5],⟨areaIndex (0,5,6),true,(88161/500000)⟩⟩,
    .regular ⟨.polynomial 38,[212,
    8,
    786,
    778,
    26],⟨areaIndex (1,5,6),true,(125473/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[13,
    26,
    22,
    774,
    68],⟨areaIndex (1,4,9),true,(32003/200000)⟩⟩,
    .regular ⟨.polynomial 13,[716,
    11,
    746,
    32,
    8],⟨areaIndex (2,4,7),true,(25959/200000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (2,4,7),true,(25959/200000)⟩,
    ⟨areaIndex (1,4,9),true,(32003/200000)⟩,
    ⟨areaIndex (1,5,6),true,(125473/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(88161/500000)⟩,
    ⟨areaIndex (0,4,6),true,(174691/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119589/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(20721/100000)⟩,
    ⟨areaIndex (4,7,9),true,(31993/250000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 40,[781,
    32,
    717,
    11,
    29],⟨areaIndex (5,6,7),true,(34173/250000)⟩⟩,
    .regular ⟨.polynomial 14,[123,
    12,
    215,
    0,
    10],⟨areaIndex (3,5,6),true,(164509/1000000)⟩⟩,
    .support 15 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [17,
    834] ⟨areaIndex (0,3,9),true,(136491/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[835,
    803,
    826,
    834,
    8,
    4,
    779],⟨areaIndex (4,6,9),true,(4311/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[831,
    785,
    7,
    190,
    23,
    4,
    46],⟨areaIndex (4,6,7),true,(71373/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[35,
    757,
    811,
    31,
    23,
    4,
    761],⟨areaIndex (5,7,9),false,(116967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[814,
    38,
    23,
    818,
    830,
    753],⟨areaIndex (2,6,8),false,(207173/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[784,
    767,
    777,
    783,
    830,
    11,
    24],⟨areaIndex (0,6,9),true,(152837/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (0,6,9),true,(152837/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(207173/500000)⟩,
    ⟨areaIndex (5,7,9),false,(116967/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71373/500000)⟩,
    ⟨areaIndex (4,6,9),true,(4311/40000)⟩,
    ⟨areaIndex (0,3,9),true,(136491/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164509/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(34173/250000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[785,
    768,
    778,
    784,
    111,
    27,
    817],⟨areaIndex (0,7,9),true,(409191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[786,
    769,
    779,
    785,
    25,
    805,
    23],⟨areaIndex (1,5,9),true,(49849/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[772,
    92,
    770,
    17,
    828,
    28,
    18],⟨areaIndex (0,5,9),true,(13983/100000)⟩⟩,
    .regular ⟨.polynomial 21,[817,
    8,
    781],⟨areaIndex (0,3,8),true,(322491/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[16,
    824,
    7],⟨areaIndex (0,4,7),true,(410437/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[819,
    5,
    765],⟨areaIndex (0,6,8),true,(338837/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[801,
    4,
    769],⟨areaIndex (1,5,8),true,(96349/250000)⟩⟩,
    .regular ⟨.polynomial 31,[775,
    11,
    767],⟨areaIndex (4,6,8),true,(11751/40000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (4,6,8),true,(11751/40000)⟩,
    ⟨areaIndex (1,5,8),true,(96349/250000)⟩,
    ⟨areaIndex (0,6,8),true,(338837/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410437/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(322491/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(13983/100000)⟩,
    ⟨areaIndex (1,5,9),true,(49849/250000)⟩,
    ⟨areaIndex (0,7,9),true,(409191/1000000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.polynomial 32,[776,
    23,
    98],⟨areaIndex (4,7,8),true,(388117/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[825,
    829,
    3],⟨areaIndex (6,7,8),false,(440203/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[843,
    789,
    6,
    765,
    826],⟨areaIndex (2,3,8),true,(30741/250000)⟩⟩,
    .regular ⟨.polynomial 35,[24,
    240,
    10,
    795,
    90],⟨areaIndex (4,7,9),true,(127973/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[838,
    3,
    7,
    787,
    835],⟨areaIndex (4,5,7),true,(93077/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[10,
    1,
    12,
    49,
    15],⟨areaIndex (0,4,9),true,(11959/100000)⟩⟩,
    .regular ⟨.polynomial 11,[9,
    8,
    96,
    834,
    830],⟨areaIndex (0,4,6),true,(174693/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[835,
    34,
    9,
    22,
    5],⟨areaIndex (0,5,6),true,(44081/250000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,5,6),true,(44081/250000)⟩,
    ⟨areaIndex (0,4,6),true,(174693/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(11959/100000)⟩,
    ⟨areaIndex (4,5,7),true,(93077/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(127973/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(30741/250000)⟩,
    ⟨areaIndex (6,7,8),false,(440203/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388117/1000000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.polynomial 37,[239,
    8,
    813,
    806,
    17],⟨areaIndex (1,4,6),true,(11217/100000)⟩⟩,
    .regular ⟨.polynomial 13,[742,
    8,
    772,
    20,
    7],⟨areaIndex (2,4,7),true,(32449/250000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [10,
    56] ⟨areaIndex (0,4,8),true,(142669/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[854,
    808,
    3,
    213,
    14,
    1,
    6],⟨areaIndex (4,6,7),true,(35687/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[58,
    780,
    834,
    20,
    840,
    10],⟨areaIndex (6,7,9),false,(268161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[837,
    61,
    15,
    841,
    853,
    776],⟨areaIndex (2,6,8),false,(82869/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[835,
    811,
    32,
    245,
    227,
    11,
    805],⟨areaIndex (3,6,8),true,(22771/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[825,
    3,
    821,
    6,
    46,
    807,
    252],⟨areaIndex (3,6,9),true,(135851/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (3,6,9),true,(135851/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(22771/125000)⟩,
    ⟨areaIndex (2,6,8),false,(82869/200000)⟩,
    ⟨areaIndex (6,7,9),false,(268161/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(35687/250000)⟩,
    ⟨areaIndex (0,4,8),true,(142669/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(32449/250000)⟩,
    ⟨areaIndex (1,4,6),true,(11217/100000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[809,
    792,
    802,
    808,
    135,
    19,
    841],⟨areaIndex (0,7,9),true,(51149/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[810,
    793,
    803,
    809,
    39,
    12,
    43],⟨areaIndex (5,7,9),true,(176739/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[10,
    220,
    815],⟨areaIndex (0,2,5),true,(384259/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[12,
    847,
    7],⟨areaIndex (0,4,7),true,(410441/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    848,
    35],⟨areaIndex (0,5,7),true,(6344/15625)⟩⟩,
    .regular ⟨.polynomial 27,[837,
    826,
    6],⟨areaIndex (1,3,8),true,(46021/125000)⟩⟩,
    .regular ⟨.polynomial 28,[838,
    826,
    6],⟨areaIndex (1,3,9),true,(321851/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[799,
    19,
    121],⟨areaIndex (4,7,8),true,(194059/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,7,8),true,(194059/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321851/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(46021/125000)⟩,
    ⟨areaIndex (0,5,7),true,(6344/15625)⟩,
    ⟨areaIndex (0,4,7),true,(410441/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(384259/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(176739/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(51149/125000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 34,[795,
    6,
    122],⟨areaIndex (5,7,8),true,(109221/250000)⟩⟩,
    .regular ⟨.polynomial 5,[6,
    14,
    866,
    859,
    870],⟨areaIndex (0,5,8),true,(150491/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[20,
    263,
    9,
    818,
    113],⟨areaIndex (4,7,9),true,(63987/500000)⟩⟩,
    .regular ⟨.polynomial 9,[146,
    1,
    31,
    6,
    851],⟨areaIndex (0,3,5),true,(206611/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[147,
    3,
    7,
    815,
    852],⟨areaIndex (3,5,7),true,(207211/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[863,
    5,
    9,
    812,
    860],⟨areaIndex (4,5,7),true,(46539/500000)⟩⟩,
    .regular ⟨.polynomial 11,[10,
    32,
    19,
    858,
    854],⟨areaIndex (0,4,6),true,(87347/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[874,
    828,
    23,
    233,
    150,
    833,
    2],⟨areaIndex (3,6,7),true,(5647/40000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (3,6,7),true,(5647/40000)⟩,
    ⟨areaIndex (0,4,6),true,(87347/500000)⟩,
    ⟨areaIndex (4,5,7),true,(46539/500000)⟩,
    ⟨areaIndex (3,5,7),true,(207211/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(206611/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(63987/500000)⟩,
    ⟨areaIndex (0,5,8),true,(150491/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(109221/250000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[875,
    829,
    24,
    234,
    12,
    22,
    2],⟨areaIndex (4,6,7),true,(142749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[79,
    801,
    855,
    41,
    5,
    47,
    823],⟨areaIndex (3,5,9),false,(302959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[80,
    802,
    856,
    42,
    153,
    2,
    821],⟨areaIndex (3,7,9),true,(142903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[859,
    83,
    37,
    863,
    869,
    5,
    818],⟨areaIndex (4,5,6),true,(9303/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[846,
    3,
    842,
    27,
    13,
    828,
    1],⟨areaIndex (3,6,9),true,(33963/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[830,
    813,
    823,
    829,
    156,
    17,
    862],⟨areaIndex (0,7,9),true,(409193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[831,
    814,
    824,
    830,
    52,
    2,
    65],⟨areaIndex (5,6,9),true,(18823/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[832,
    815,
    825,
    831,
    10,
    9,
    14],⟨areaIndex (5,7,9),true,(8837/50000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (5,7,9),true,(8837/50000)⟩,
    ⟨areaIndex (5,6,9),true,(18823/125000)⟩,
    ⟨areaIndex (0,7,9),true,(409193/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33963/250000)⟩,
    ⟨areaIndex (4,5,6),true,(9303/100000)⟩,
    ⟨areaIndex (3,7,9),true,(142903/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(302959/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142749/1000000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[833,
    816,
    826,
    832,
    8,
    7,
    88],⟨areaIndex (6,7,9),true,(32373/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[819,
    139,
    817,
    14,
    875,
    20,
    15],⟨areaIndex (0,5,9),true,(139831/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[881,
    870,
    10],⟨areaIndex (0,3,7),true,(13087/40000)⟩⟩,
    .regular ⟨.polynomial 22,[12,
    871,
    10],⟨areaIndex (0,4,7),true,(410443/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[860,
    848,
    7],⟨areaIndex (1,3,9),true,(80463/250000)⟩⟩,
    .regular ⟨.polynomial 32,[821,
    18,
    143],⟨areaIndex (4,7,8),true,(388119/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[817,
    7,
    814],⟨areaIndex (5,6,8),true,(42073/125000)⟩⟩,
    .regular ⟨.polynomial 34,[818,
    7,
    145],⟨areaIndex (5,7,8),true,(87377/200000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (5,7,8),true,(87377/200000)⟩,
    ⟨areaIndex (5,6,8),true,(42073/125000)⟩,
    ⟨areaIndex (4,7,8),true,(388119/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80463/250000)⟩,
    ⟨areaIndex (0,4,7),true,(410443/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(13087/40000)⟩,
    ⟨areaIndex (0,5,9),true,(139831/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(32373/200000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 10,[5,
    0,
    27,
    835,
    872],⟨areaIndex (3,5,7),true,(51803/250000)⟩⟩,
    .regular ⟨.polynomial 36,[7,
    22,
    11,
    93,
    59],⟨areaIndex (0,4,9),true,(119591/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[6,
    52,
    39,
    878,
    874],⟨areaIndex (0,4,6),true,(34939/200000)⟩⟩,
    .regular ⟨.polynomial 38,[282,
    4,
    856,
    848,
    37],⟨areaIndex (1,5,6),true,(62737/500000)⟩⟩,
    .regular ⟨.polynomial 39,[7,
    96,
    58,
    844,
    18],⟨areaIndex (1,4,9),true,(160017/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[786,
    16,
    131,
    21,
    40],⟨areaIndex (2,3,6),true,(52977/500000)⟩⟩,
    .regular ⟨.polynomial 13,[787,
    8,
    817,
    21,
    52],⟨areaIndex (2,4,7),true,(129797/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[23,
    8,
    40,
    70,
    53],⟨areaIndex (3,5,6),true,(16451/100000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (3,5,6),true,(16451/100000)⟩,
    ⟨areaIndex (2,4,7),true,(129797/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52977/500000)⟩,
    ⟨areaIndex (1,4,9),true,(160017/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62737/500000)⟩,
    ⟨areaIndex (0,4,6),true,(34939/200000)⟩,
    ⟨areaIndex (0,4,9),true,(119591/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(51803/250000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[904,
    872,
    895,
    903,
    6,
    3,
    848],⟨areaIndex (4,6,9),true,(1684/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[850,
    833,
    843,
    849,
    896,
    6,
    59],⟨areaIndex (0,6,9),true,(76419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[851,
    834,
    844,
    850,
    15,
    14,
    883],⟨areaIndex (0,7,9),true,(204597/500000)⟩⟩,
    .regular ⟨.polynomial 22,[8,
    887,
    26],⟨areaIndex (0,4,7),true,(102611/250000)⟩⟩,
    .regular ⟨.polynomial 24,[882,
    2,
    828],⟨areaIndex (0,6,8),true,(169419/500000)⟩⟩,
    .regular ⟨.polynomial 26,[9,
    877,
    5],⟨areaIndex (1,3,5),true,(47873/125000)⟩⟩,
    .regular ⟨.polynomial 31,[838,
    5,
    830],⟨areaIndex (4,6,8),true,(18361/62500)⟩⟩,
    .regular ⟨.polynomial 0,[887,
    891,
    2],⟨areaIndex (6,7,8),false,(220101/500000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (6,7,8),false,(220101/500000)⟩,
    ⟨areaIndex (4,6,8),true,(18361/62500)⟩,
    ⟨areaIndex (1,3,5),true,(47873/125000)⟩,
    ⟨areaIndex (0,6,8),true,(169419/500000)⟩,
    ⟨areaIndex (0,4,7),true,(102611/250000)⟩,
    ⟨areaIndex (0,7,9),true,(204597/500000)⟩,
    ⟨areaIndex (0,6,9),true,(76419/500000)⟩,
    ⟨areaIndex (4,6,9),true,(1684/15625)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.polynomial 7,[829,
    3,
    905,
    892,
    888],⟨areaIndex (0,2,6),true,(14367/125000)⟩⟩,
    .regular ⟨.polynomial 35,[15,
    30,
    6,
    857,
    152],⟨areaIndex (4,7,9),true,(5119/40000)⟩⟩,
    .regular ⟨.polynomial 11,[6,
    5,
    55,
    894,
    890],⟨areaIndex (0,4,6),true,(21837/125000)⟩⟩,
    .regular ⟨.polynomial 12,[895,
    20,
    6,
    82,
    3],⟨areaIndex (0,5,6),true,(7053/40000)⟩⟩,
    .regular ⟨.polynomial 14,[36,
    21,
    53,
    83,
    4],⟨areaIndex (3,5,6),true,(164511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[912,
    866,
    1,
    4,
    910,
    98],⟨areaIndex (2,6,8),true,(3857/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[913,
    867,
    2,
    5,
    895,
    833,
    22],⟨areaIndex (6,7,8),true,(63213/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[895,
    0,
    10,
    899,
    895],⟨areaIndex (0,6,8),false,(131547/250000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (0,6,8),false,(131547/250000)⟩,
    ⟨areaIndex (6,7,8),true,(63213/250000)⟩,
    ⟨areaIndex (2,6,8),true,(3857/25000)⟩,
    ⟨areaIndex (3,5,6),true,(164511/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(7053/40000)⟩,
    ⟨areaIndex (0,4,6),true,(21837/125000)⟩,
    ⟨areaIndex (4,7,9),true,(5119/40000)⟩,
    ⟨areaIndex (0,2,6),true,(14367/125000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[896,
    1,
    11,
    900,
    912,
    835],⟨areaIndex (2,6,8),false,(414343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[866,
    849,
    859,
    865,
    11,
    885,
    74],⟨areaIndex (1,5,9),true,(199397/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[867,
    850,
    860,
    866,
    20,
    872,
    4],⟨areaIndex (2,6,9),true,(53281/500000)⟩⟩,
    .regular ⟨.polynomial 18,[914,
    10,
    21],⟨areaIndex (0,2,3),true,(31389/100000)⟩⟩,
    .regular ⟨.polynomial 19,[8,
    11,
    873],⟨areaIndex (0,2,5),true,(384261/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[10,
    905,
    44],⟨areaIndex (0,4,7),true,(82089/200000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    906,
    93],⟨areaIndex (0,5,7),true,(406017/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[310,
    883,
    4],⟨areaIndex (1,2,9),true,(41041/125000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (1,2,9),true,(41041/125000)⟩,
    ⟨areaIndex (0,5,7),true,(406017/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(82089/200000)⟩,
    ⟨areaIndex (0,2,5),true,(384261/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(31389/100000)⟩,
    ⟨areaIndex (2,6,9),true,(53281/500000)⟩,
    ⟨areaIndex (1,5,9),true,(199397/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414343/1000000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 26,[28,
    896,
    11],⟨areaIndex (1,3,5),true,(76597/200000)⟩⟩,
    .regular ⟨.polynomial 29,[884,
    7,
    852],⟨areaIndex (1,5,8),true,(385397/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[6,
    111,
    5,
    79,
    922],⟨areaIndex (2,3,5),true,(38259/200000)⟩⟩,
    .regular ⟨.polynomial 8,[924,
    851,
    905,
    13,
    11],⟨areaIndex (2,8,9),true,(37431/250000)⟩⟩,
    .regular ⟨.polynomial 42,[909,
    852,
    906,
    13,
    12],⟨areaIndex (7,8,9),true,(83573/500000)⟩⟩,
    .regular ⟨.polynomial 37,[316,
    22,
    890,
    883,
    12],⟨areaIndex (1,4,6),true,(112171/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[883,
    15,
    819,
    39,
    13],⟨areaIndex (5,6,7),true,(136693/1000000)⟩⟩,
    .support 16 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    15] ⟨areaIndex (0,4,8),true,(14267/100000)⟩]
def state106 : List Endpoint := [⟨areaIndex (0,4,8),true,(14267/100000)⟩,
    ⟨areaIndex (5,6,7),true,(136693/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(112171/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(83573/500000)⟩,
    ⟨areaIndex (2,8,9),true,(37431/250000)⟩,
    ⟨areaIndex (2,3,5),true,(38259/200000)⟩,
    ⟨areaIndex (1,5,8),true,(385397/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(76597/200000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[931,
    885,
    20,
    23,
    10,
    33,
    58],⟨areaIndex (4,6,7),true,(571/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[17,
    857,
    911,
    31,
    928,
    924],⟨areaIndex (0,3,9),false,(215451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[18,
    858,
    912,
    32,
    11,
    3,
    862],⟨areaIndex (5,7,9),false,(467867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[19,
    859,
    913,
    33,
    919,
    27],⟨areaIndex (6,7,9),false,(838/3125)⟩⟩,
    .regular ⟨.polynomial 22,[25,
    920,
    3],⟨areaIndex (0,4,7),true,(205223/500000)⟩⟩,
    .regular ⟨.polynomial 30,[9,
    132,
    864],⟨areaIndex (2,5,8),true,(411951/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[870,
    28,
    9],⟨areaIndex (4,7,8),true,(388121/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[866,
    55,
    10],⟨areaIndex (5,7,8),true,(218443/500000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (5,7,8),true,(218443/500000)⟩,
    ⟨areaIndex (4,7,8),true,(388121/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411951/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205223/500000)⟩,
    ⟨areaIndex (6,7,9),false,(838/3125)⟩,
    ⟨areaIndex (5,7,9),false,(467867/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(215451/500000)⟩,
    ⟨areaIndex (4,6,7),true,(571/4000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.polynomial 41,[930,
    1,
    3,
    879,
    927],⟨areaIndex (4,5,7),true,(93079/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[55,
    31,
    38,
    141,
    6],⟨areaIndex (0,4,9),true,(14949/125000)⟩⟩,
    .regular ⟨.polynomial 11,[5,
    37,
    10,
    926,
    922],⟨areaIndex (0,4,6),true,(174697/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[927,
    52,
    38,
    12,
    35],⟨areaIndex (0,5,6),true,(88163/500000)⟩⟩,
    .regular ⟨.polynomial 43,[833,
    63,
    25,
    68,
    8],⟨areaIndex (2,3,6),true,(21191/200000)⟩⟩,
    .regular ⟨.polynomial 13,[834,
    6,
    864,
    12,
    37],⟨areaIndex (2,4,7),true,(64899/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[945,
    899,
    2,
    37,
    9,
    0,
    5],⟨areaIndex (4,6,7),true,(142751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[896,
    879,
    889,
    895,
    20,
    902,
    9],⟨areaIndex (2,5,9),true,(42307/250000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (2,5,9),true,(42307/250000)⟩,
    ⟨areaIndex (4,6,7),true,(142751/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64899/500000)⟩,
    ⟨areaIndex (2,3,6),true,(21191/200000)⟩,
    ⟨areaIndex (0,5,6),true,(88163/500000)⟩,
    ⟨areaIndex (0,4,6),true,(174697/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(14949/125000)⟩,
    ⟨areaIndex (4,5,7),true,(93079/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[897,
    880,
    890,
    896,
    55,
    7,
    8],⟨areaIndex (5,7,9),true,(176741/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[944,
    40,
    4],⟨areaIndex (0,2,3),true,(313891/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[6,
    41,
    903],⟨areaIndex (0,2,5),true,(192131/500000)⟩⟩,
    .regular ⟨.polynomial 22,[8,
    935,
    4],⟨areaIndex (0,4,7),true,(25653/62500)⟩⟩,
    .regular ⟨.polynomial 23,[8,
    936,
    21],⟨areaIndex (0,5,7),true,(406019/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    5,
    880],⟨areaIndex (2,5,8),true,(25747/62500)⟩⟩,
    .regular ⟨.polynomial 34,[881,
    5,
    25],⟨areaIndex (5,7,8),true,(436887/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[68,
    0,
    2,
    898,
    935],⟨areaIndex (3,5,7),true,(207213/1000000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (3,5,7),true,(207213/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436887/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(25747/62500)⟩,
    ⟨areaIndex (0,5,7),true,(406019/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(25653/62500)⟩,
    ⟨areaIndex (0,2,5),true,(192131/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313891/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(176741/1000000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.polynomial 11,[4,
    51,
    24,
    940,
    936],⟨areaIndex (0,4,6),true,(87349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[906,
    889,
    899,
    905,
    1,
    16,
    2],⟨areaIndex (5,7,9),true,(88371/500000)⟩⟩,
    .regular ⟨.polynomial 22,[1,
    942,
    11],⟨areaIndex (0,4,7),true,(410449/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[886,
    1,
    30],⟨areaIndex (5,7,8),true,(54611/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[909,
    892,
    902,
    908,
    73,
    1,
    941],⟨areaIndex (0,7,9),true,(81839/200000)⟩⟩,
    .regular ⟨.polynomial 35,[19,
    82,
    0,
    909,
    27],⟨areaIndex (4,7,9),true,(15997/125000)⟩⟩,
    .regular ⟨.polynomial 32,[894,
    0,
    33],⟨areaIndex (4,7,8),true,(194061/500000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (4,7,8),true,(194061/500000)⟩,
    ⟨areaIndex (4,7,9),true,(15997/125000)⟩,
    ⟨areaIndex (0,7,9),true,(81839/200000)⟩,
    ⟨areaIndex (5,7,8),true,(54611/125000)⟩,
    ⟨areaIndex (0,4,7),true,(410449/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(88371/500000)⟩,
    ⟨areaIndex (0,4,6),true,(87349/500000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def bounds : List Endpoint := state110

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage148Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed81 S ht hg hbox hs,
      seed80 S ht hg hbox hs,
      seed79 S ht hg hbox hs,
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
      clause36_holds S hs,
      clause37_holds S hs,
      clause38_holds S hs,
      clause39_holds S hs,
      clause40_holds S hs,
      clause41_holds S hs,
      clause42_holds S hs,
      clause43_holds S hs,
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
  have h104 := replayFast_sound hs S.domain.area_vars hc h103 checked103
  have h105 := replayFast_sound hs S.domain.area_vars hc h104 checked104
  have h106 := replayFast_sound hs S.domain.area_vars hc h105 checked105
  have h107 := replayFast_sound hs S.domain.area_vars hc h106 checked106
  have h108 := replayFast_sound hs S.domain.area_vars hc h107 checked107
  have h109 := replayFast_sound hs S.domain.area_vars hc h108 checked108
  have h110 := replayFast_sound hs S.domain.area_vars hc h109 checked109
  have h111 := replayFast_sound hs S.domain.area_vars hc h110 checked110
  exact h111

theorem bound248 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(1327/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound322 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98409/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1726 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,9),true,(5813/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(322491/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1839 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(30741/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1874 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(22771/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1888 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(46021/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1915 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(5647/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1928 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),true,(32373/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1934 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(13087/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1938 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(80463/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1943 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(42073/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1953 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(62737/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1954 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),true,(160017/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1968 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(76419/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1974 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(169419/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1995 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(63213/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2022 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,9),true,(41041/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2024 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(76597/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2025 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(385397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2031 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(83573/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2032 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,6),true,(112171/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2033 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(136693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2034 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(14267/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2068 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(14949/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2070 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,6),true,(88163/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2071 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,6),true,(21191/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2076 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(142751/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2083 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(313891/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2085 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(192131/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2087 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(406019/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2090 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(25747/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2095 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(87349/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(410449/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2101 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(54611/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),true,(81839/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2104 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(15997/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2108 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(194061/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Areas
