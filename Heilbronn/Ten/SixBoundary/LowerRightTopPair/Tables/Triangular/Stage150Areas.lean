module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 150 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Areas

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

theorem previous149 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(294409113/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (294409113/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(156967/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1487 S ht (previous149 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(198104794813/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (198104794813/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(76869/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1448 S ht (previous149 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(90559161681/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (90559161681/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(57471/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1244 S ht (previous149 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound245 S ht (previous149 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(230717024461/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (230717024461/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(206717/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1461 S ht (previous149 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(32719/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1297 S ht (previous149 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(8646232877/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (8646232877/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(174767/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1481 S ht (previous149 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(410569/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1510 S ht (previous149 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(28539/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1432 S ht (previous149 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(3191515201/4000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (3191515201/4000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(119649/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1496 S ht (previous149 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(176403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1425 S ht (previous149 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(406143/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1450 S ht (previous149 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(139857/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1402 S ht (previous149 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(1059/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1407 S ht (previous149 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(6577/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1277 S ht (previous149 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(1911/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1398 S ht (previous149 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(181118258379/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (181118258379/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(12877/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound813 S ht (previous149 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(191549/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1454 S ht (previous149 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(73637/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound846 S ht (previous149 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(682319721/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (682319721/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(20117/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1477 S ht (previous149 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(178593/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (178593/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(80071/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1497 S ht (previous149 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(125519/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1428 S ht (previous149 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(38547/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1471 S ht (previous149 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(13249/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1483 S ht (previous149 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(61489/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound743 S ht (previous149 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(129847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1506 S ht (previous149 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(412017/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1373 S ht (previous149 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound248 S ht (previous149 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(508811457/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (508811457/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(164579/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1333 S ht (previous149 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(103633/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1462 S ht (previous149 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(2849/5000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (2849/5000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(2123/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1475 S ht (previous149 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(142911/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1271 S ht (previous149 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(1163/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1394 S ht (previous149 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(5819/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1480 S ht (previous149 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93011/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1484 S ht (previous149 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(77869941267/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (77869941267/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(8003/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1495 S ht (previous149 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(6837/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1331 S ht (previous149 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(336633/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1416 S ht (previous149 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(109243/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1492 S ht (previous149 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),false,(467813/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1435 S ht (previous149 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),false,(268123/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage149Areas.bound1351 S ht (previous149 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage150Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),false,(268123/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),false,(467813/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (5,7,8),true,(109243/250000)⟩,
    ⟨areaIndex (5,6,8),true,(336633/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(6837/50000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(8003/62500)⟩,
    ⟨areaIndex (4,7,8),false,(77869941267/100000000000)⟩,
    ⟨areaIndex (4,5,9),true,(93011/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(5819/62500)⟩,
    ⟨areaIndex (4,5,6),true,(1163/12500)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(142911/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(2123/15625)⟩,
    ⟨areaIndex (3,5,8),false,(2849/5000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(103633/500000)⟩,
    ⟨areaIndex (3,5,6),true,(164579/1000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(508811457/1000000000)⟩,
    ⟨areaIndex (2,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(412017/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(129847/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(61489/500000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(13249/125000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(38547/100000)⟩,
    ⟨areaIndex (1,5,6),true,(125519/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(80071/500000)⟩,
    ⟨areaIndex (1,4,7),false,(178593/200000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(20117/62500)⟩,
    ⟨areaIndex (1,3,8),false,(682319721/1000000000)⟩,
    ⟨areaIndex (1,3,8),true,(73637/200000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(191549/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(12877/100000)⟩,
    ⟨areaIndex (1,2,5),false,(181118258379/250000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(1911/12500)⟩,
    ⟨areaIndex (0,6,8),false,(6577/12500)⟩,
    ⟨areaIndex (0,6,8),true,(1059/3125)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(139857/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406143/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176403/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119649/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(3191515201/4000000000)⟩,
    ⟨areaIndex (0,4,8),true,(28539/200000)⟩,
    ⟨areaIndex (0,4,7),true,(410569/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174767/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(8646232877/12500000000)⟩,
    ⟨areaIndex (0,3,7),true,(32719/100000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(206717/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(230717024461/250000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,7),true,(105639/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(57471/500000)⟩,
    ⟨areaIndex (0,2,5),false,(90559161681/125000000000)⟩,
    ⟨areaIndex (0,2,5),true,(76869/200000)⟩,
    ⟨areaIndex (0,2,4),false,(198104794813/250000000000)⟩,
    ⟨areaIndex (0,2,3),true,(156967/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(294409113/500000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨2,0,3,5,8⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def terms4 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause4 : Clause := [(terms4.index facts).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation5 : Relation := .affine (0,3,6,7)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,3,8,9)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,4,6,7)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,6,8,9)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (1,2,6,9)
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,3,6,8)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,5,8,9)
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .affine (2,5,8,9)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (4,6,8,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (4,7,8,9)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (5,6,8,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (5,7,8,9)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .fan (0,7,8) 6
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨6,2,3,7,9⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def terms32 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause32 : Clause := [(terms32.index facts).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .affine (0,2,3,6)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (0,2,5,6)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (0,5,6,7)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (1,3,5,6)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (1,3,6,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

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
    clause40]

def steps0 : List Step := [.regular ⟨.polynomial 0,[78,
    26,
    76,
    31,
    71],⟨areaIndex (2,3,5),true,(191373/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[77,
    64,
    73,
    67,
    78],⟨areaIndex (0,5,8),true,(6021/40000)⟩⟩,
    .regular ⟨.polynomial 2,[76,
    28,
    74,
    29,
    77],⟨areaIndex (2,6,8),true,(154309/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[75,
    3,
    54,
    0,
    58],⟨areaIndex (2,8,9),true,(149737/1000000)⟩⟩,
    .support 4 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [47,
    84] ⟨areaIndex (0,3,9),true,(4269/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[85,
    51,
    74,
    84,
    66,
    45,
    28],⟨areaIndex (4,6,9),true,(107813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[81,
    33,
    66,
    80,
    74,
    38,
    27],⟨areaIndex (3,6,7),true,(141191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[82,
    34,
    67,
    81,
    71,
    35,
    20],⟨areaIndex (4,6,7),true,(142803/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,6,7),true,(142803/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(141191/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107813/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(4269/31250)⟩,
    ⟨areaIndex (2,8,9),true,(149737/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(154309/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(6021/40000)⟩,
    ⟨areaIndex (2,3,5),true,(191373/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[83,
    35,
    68,
    82,
    61,
    33,
    13],⟨areaIndex (6,7,8),true,(252881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[64,
    9,
    60,
    63,
    78,
    76],⟨areaIndex (0,3,9),false,(215371/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    10,
    61,
    64,
    80,
    32,
    29],⟨areaIndex (3,5,9),false,(151373/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[66,
    11,
    62,
    65,
    64,
    2],⟨areaIndex (7,8,9),true,(4179/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[64,
    3,
    68,
    69,
    64],⟨areaIndex (0,6,8),false,(526157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[65,
    4,
    69,
    70,
    84,
    38],⟨areaIndex (2,6,8),false,(207123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[64,
    41,
    53,
    63,
    59,
    45,
    34],⟨areaIndex (3,6,8),true,(91093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[59,
    0,
    51,
    61,
    63,
    47,
    40],⟨areaIndex (2,6,7),true,(98411/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,6,7),true,(98411/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(91093/500000)⟩,
    ⟨areaIndex (2,6,8),false,(207123/500000)⟩,
    ⟨areaIndex (0,6,8),false,(526157/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(4179/25000)⟩,
    ⟨areaIndex (3,5,9),false,(151373/500000)⟩,
    ⟨areaIndex (0,3,9),false,(215371/500000)⟩,
    ⟨areaIndex (6,7,8),true,(252881/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[40,
    24,
    31,
    39,
    85,
    81,
    72],⟨areaIndex (0,6,9),true,(76443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[41,
    25,
    32,
    40,
    85,
    81,
    70],⟨areaIndex (0,7,9),true,(25579/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[42,
    26,
    33,
    41,
    65,
    60,
    56],⟨areaIndex (1,5,9),true,(199481/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[43,
    27,
    34,
    42,
    18,
    49,
    45],⟨areaIndex (2,5,9),true,(16929/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[44,
    28,
    35,
    43,
    53,
    49,
    17],⟨areaIndex (2,6,9),true,(5329/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[45,
    29,
    36,
    44,
    43,
    35,
    27],⟨areaIndex (5,6,9),true,(150639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[46,
    30,
    37,
    45,
    43,
    35,
    27],⟨areaIndex (5,7,9),true,(88411/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[47,
    31,
    38,
    46,
    16,
    15,
    14],⟨areaIndex (6,7,9),true,(1619/10000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,9),true,(1619/10000)⟩,
    ⟨areaIndex (5,7,9),true,(88411/500000)⟩,
    ⟨areaIndex (5,6,9),true,(150639/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(5329/50000)⟩,
    ⟨areaIndex (2,5,9),true,(16929/100000)⟩,
    ⟨areaIndex (1,5,9),true,(199481/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(25579/62500)⟩,
    ⟨areaIndex (0,6,9),true,(76443/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 5,[93,
    81,
    17],⟨areaIndex (0,3,7),true,(327191/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[76,
    20,
    40],⟨areaIndex (0,3,8),true,(20163/62500)⟩⟩,
    .regular ⟨.polynomial 7,[91,
    83,
    18],⟨areaIndex (0,4,7),true,(41057/100000)⟩⟩,
    .regular ⟨.polynomial 8,[78,
    10,
    27],⟨areaIndex (0,6,8),true,(169443/500000)⟩⟩,
    .regular ⟨.polynomial 9,[77,
    63,
    7],⟨areaIndex (1,2,9),true,(6567/20000)⟩⟩,
    .regular ⟨.polynomial 10,[75,
    65,
    14],⟨areaIndex (1,3,8),true,(184093/500000)⟩⟩,
    .regular ⟨.polynomial 11,[64,
    11,
    32],⟨areaIndex (1,5,8),true,(385481/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[27,
    11,
    33],⟨areaIndex (2,5,8),true,(412027/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,8),true,(412027/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(385481/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(184093/500000)⟩,
    ⟨areaIndex (1,2,9),true,(6567/20000)⟩,
    ⟨areaIndex (0,6,8),true,(169443/500000)⟩,
    ⟨areaIndex (0,4,7),true,(41057/100000)⟩,
    ⟨areaIndex (0,3,8),true,(20163/62500)⟩,
    ⟨areaIndex (0,3,7),true,(327191/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 13,[40,
    26,
    32],⟨areaIndex (4,6,8),true,(293813/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[41,
    42,
    21],⟨areaIndex (4,7,8),true,(24263/62500)⟩⟩,
    .regular ⟨.polynomial 15,[36,
    12,
    34],⟨areaIndex (5,6,8),true,(336639/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    12,
    23],⟨areaIndex (5,7,8),true,(218491/500000)⟩⟩,
    .regular ⟨.polynomial 17,[88,
    93,
    8],⟨areaIndex (6,7,8),false,(55019/125000)⟩⟩,
    .regular ⟨.polynomial 0,[115,
    5,
    113,
    68,
    108],⟨areaIndex (2,3,5),true,(11961/62500)⟩⟩,
    .regular ⟨.polynomial 18,[110,
    55,
    12,
    63,
    90],⟨areaIndex (2,3,8),true,(61491/500000)⟩⟩,
    .regular ⟨.polynomial 2,[113,
    7,
    111,
    66,
    114],⟨areaIndex (2,6,8),true,(154311/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,8),true,(154311/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(61491/500000)⟩,
    ⟨areaIndex (2,3,5),true,(11961/62500)⟩,
    ⟨areaIndex (6,7,8),false,(55019/125000)⟩,
    ⟨areaIndex (5,7,8),true,(218491/500000)⟩,
    ⟨areaIndex (5,6,8),true,(336639/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(24263/62500)⟩,
    ⟨areaIndex (4,6,8),true,(293813/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 3,[112,
    40,
    91,
    0,
    27],⟨areaIndex (2,8,9),true,(74869/500000)⟩⟩,
    .regular ⟨.polynomial 19,[102,
    57,
    23,
    64,
    31],⟨areaIndex (4,7,9),true,(128059/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[17,
    6,
    101,
    59,
    94],⟨areaIndex (3,5,7),true,(20727/100000)⟩⟩,
    .regular ⟨.polynomial 21,[101,
    1,
    25,
    54,
    46],⟨areaIndex (0,4,9),true,(59827/500000)⟩⟩,
    .regular ⟨.polynomial 22,[17,
    16,
    107,
    101,
    96],⟨areaIndex (0,4,6),true,(174771/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[102,
    10,
    17,
    52,
    8],⟨areaIndex (0,5,6),true,(22051/125000)⟩⟩,
    .regular ⟨.polynomial 24,[99,
    46,
    97,
    37,
    33],⟨areaIndex (7,8,9),true,(167161/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[96,
    14,
    83,
    76,
    33],⟨areaIndex (1,4,6),true,(112211/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,4,6),true,(112211/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(167161/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(22051/125000)⟩,
    ⟨areaIndex (0,4,6),true,(174771/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59827/500000)⟩,
    ⟨areaIndex (3,5,7),true,(20727/100000)⟩,
    ⟨areaIndex (4,7,9),true,(128059/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(74869/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 26,[97,
    13,
    84,
    75,
    34],⟨areaIndex (1,5,6),true,(31381/250000)⟩⟩,
    .regular ⟨.polynomial 27,[92,
    60,
    30,
    72,
    38],⟨areaIndex (1,4,9),true,(32033/200000)⟩⟩,
    .regular ⟨.polynomial 28,[34,
    68,
    29,
    43,
    51],⟨areaIndex (2,3,6),true,(52997/500000)⟩⟩,
    .regular ⟨.polynomial 29,[35,
    17,
    76,
    43,
    14],⟨areaIndex (2,4,7),true,(2597/20000)⟩⟩,
    .regular ⟨.polynomial 30,[79,
    43,
    36,
    17,
    38],⟨areaIndex (5,6,7),true,(136747/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[46,
    18,
    38,
    0,
    16],⟨areaIndex (3,5,6),true,(41147/250000)⟩⟩,
    .support 32 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    41] ⟨areaIndex (0,4,8),true,(17837/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[135,
    101,
    124,
    134,
    11,
    5,
    78],⟨areaIndex (4,6,9),true,(53909/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,9),true,(53909/500000)⟩,
    ⟨areaIndex (0,4,8),true,(17837/125000)⟩,
    ⟨areaIndex (3,5,6),true,(41147/250000)⟩,
    ⟨areaIndex (5,6,7),true,(136747/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(2597/20000)⟩,
    ⟨areaIndex (2,3,6),true,(52997/500000)⟩,
    ⟨areaIndex (1,4,9),true,(32033/200000)⟩,
    ⟨areaIndex (1,5,6),true,(31381/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[131,
    83,
    10,
    130,
    31,
    88,
    13],⟨areaIndex (3,6,7),true,(17649/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[132,
    84,
    11,
    131,
    30,
    5,
    70],⟨areaIndex (4,6,7),true,(35701/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[133,
    85,
    12,
    132,
    111,
    83,
    22],⟨areaIndex (6,7,8),true,(126441/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[46,
    59,
    110,
    42,
    128,
    126],⟨areaIndex (0,3,9),false,(430741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[47,
    60,
    111,
    43,
    35,
    3,
    77],⟨areaIndex (3,7,9),true,(2233/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[48,
    61,
    112,
    44,
    120,
    8,
    65],⟨areaIndex (5,7,9),false,(46781/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[49,
    62,
    113,
    45,
    119,
    25],⟨areaIndex (6,7,9),false,(134059/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[115,
    4,
    35,
    120,
    115],⟨areaIndex (0,6,8),false,(131539/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,6,8),false,(131539/250000)⟩,
    ⟨areaIndex (6,7,9),false,(134059/500000)⟩,
    ⟨areaIndex (5,7,9),false,(46781/100000)⟩,
    ⟨areaIndex (3,7,9),true,(2233/15625)⟩,
    ⟨areaIndex (0,3,9),false,(430741/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(126441/500000)⟩,
    ⟨areaIndex (4,6,7),true,(35701/250000)⟩,
    ⟨areaIndex (3,6,7),true,(17649/125000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[116,
    5,
    36,
    121,
    135,
    89],⟨areaIndex (2,6,8),false,(414239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[117,
    18,
    116,
    47,
    117],⟨areaIndex (0,7,9),false,(611877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    42,
    49,
    123,
    147,
    114,
    37],⟨areaIndex (1,2,6),true,(128771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[117,
    94,
    18,
    0,
    37,
    28,
    87],⟨areaIndex (3,6,8),true,(182189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[109,
    10,
    105,
    20,
    111,
    91,
    7],⟨areaIndex (3,6,9),true,(135873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[93,
    77,
    84,
    92,
    138,
    24,
    41],⟨areaIndex (0,6,9),true,(19111/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[94,
    78,
    85,
    93,
    45,
    43,
    123],⟨areaIndex (0,7,9),true,(81853/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[95,
    79,
    86,
    94,
    118,
    113,
    40],⟨areaIndex (1,5,9),true,(199483/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,5,9),true,(199483/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(81853/200000)⟩,
    ⟨areaIndex (0,6,9),true,(19111/125000)⟩,
    ⟨areaIndex (3,6,9),true,(135873/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(182189/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128771/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(611877/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414239/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[96,
    80,
    87,
    95,
    34,
    102,
    40],⟨areaIndex (2,5,9),true,(42323/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[97,
    81,
    88,
    96,
    22,
    102,
    33],⟨areaIndex (2,6,9),true,(106581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[98,
    82,
    89,
    97,
    20,
    88,
    39],⟨areaIndex (5,6,9),true,(75321/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[99,
    83,
    90,
    98,
    32,
    88,
    39],⟨areaIndex (5,7,9),true,(22103/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[86,
    29,
    84,
    34,
    142,
    135,
    74],⟨areaIndex (0,5,9),true,(69929/500000)⟩⟩,
    .regular ⟨.polynomial 33,[146,
    151,
    26],⟨areaIndex (0,2,3),true,(19621/62500)⟩⟩,
    .regular ⟨.polynomial 34,[32,
    152,
    105],⟨areaIndex (0,2,5),true,(7687/20000)⟩⟩,
    .regular ⟨.polynomial 5,[148,
    136,
    22],⟨areaIndex (0,3,7),true,(40899/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,7),true,(40899/125000)⟩,
    ⟨areaIndex (0,2,5),true,(7687/20000)⟩,
    ⟨areaIndex (0,2,3),true,(19621/62500)⟩,
    ⟨areaIndex (0,5,9),true,(69929/500000)⟩,
    ⟨areaIndex (5,7,9),true,(22103/125000)⟩,
    ⟨areaIndex (5,6,9),true,(75321/500000)⟩,
    ⟨areaIndex (2,6,9),true,(106581/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(42323/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 7,[35,
    137,
    22],⟨areaIndex (0,4,7),true,(16423/40000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    138,
    28],⟨areaIndex (0,5,7),true,(81231/200000)⟩⟩,
    .regular ⟨.polynomial 8,[133,
    12,
    82],⟨areaIndex (0,6,8),true,(42361/125000)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    129,
    29],⟨areaIndex (1,3,5),true,(47889/125000)⟩⟩,
    .regular ⟨.polynomial 10,[130,
    120,
    16],⟨areaIndex (1,3,8),true,(368189/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[131,
    120,
    16],⟨areaIndex (1,3,9),true,(321873/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[120,
    14,
    88],⟨areaIndex (1,5,8),true,(385483/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[46,
    14,
    89],⟨areaIndex (2,5,8),true,(41203/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,5,8),true,(41203/100000)⟩,
    ⟨areaIndex (1,5,8),true,(385483/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321873/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(368189/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(47889/125000)⟩,
    ⟨areaIndex (0,6,8),true,(42361/125000)⟩,
    ⟨areaIndex (0,5,7),true,(81231/200000)⟩,
    ⟨areaIndex (0,4,7),true,(16423/40000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 13,[96,
    32,
    88],⟨areaIndex (4,6,8),true,(146909/500000)⟩⟩,
    .regular ⟨.polynomial 14,[97,
    47,
    42],⟨areaIndex (4,7,8),true,(19411/50000)⟩⟩,
    .regular ⟨.polynomial 15,[92,
    15,
    90],⟨areaIndex (5,6,8),true,(168321/500000)⟩⟩,
    .regular ⟨.polynomial 16,[93,
    15,
    44],⟨areaIndex (5,7,8),true,(87397/200000)⟩⟩,
    .regular ⟨.polynomial 17,[144,
    149,
    9],⟨areaIndex (6,7,8),false,(8803/20000)⟩⟩,
    .regular ⟨.polynomial 0,[15,
    5,
    14,
    54,
    164],⟨areaIndex (2,3,5),true,(9569/50000)⟩⟩,
    .regular ⟨.polynomial 1,[15,
    39,
    166,
    160,
    171],⟨areaIndex (0,5,8),true,(75263/500000)⟩⟩,
    .regular ⟨.polynomial 38,[168,
    12,
    167,
    152,
    147],⟨areaIndex (0,2,6),true,(114943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,6),true,(114943/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(75263/500000)⟩,
    ⟨areaIndex (2,3,5),true,(9569/50000)⟩,
    ⟨areaIndex (6,7,8),false,(8803/20000)⟩,
    ⟨areaIndex (5,7,8),true,(87397/200000)⟩,
    ⟨areaIndex (5,6,8),true,(168321/500000)⟩,
    ⟨areaIndex (4,7,8),true,(19411/50000)⟩,
    ⟨areaIndex (4,6,8),true,(146909/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 19,[52,
    35,
    25,
    119,
    36],⟨areaIndex (4,7,9),true,(64031/500000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    2,
    71,
    15,
    149],⟨areaIndex (0,3,5),true,(206733/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[18,
    6,
    16,
    115,
    150],⟨areaIndex (3,5,7),true,(207273/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[165,
    9,
    18,
    111,
    161],⟨areaIndex (4,5,7),true,(46553/500000)⟩⟩,
    .regular ⟨.polynomial 21,[23,
    3,
    29,
    111,
    38],⟨areaIndex (0,4,9),true,(14957/125000)⟩⟩,
    .regular ⟨.polynomial 22,[20,
    18,
    46,
    158,
    153],⟨areaIndex (0,4,6),true,(87387/500000)⟩⟩,
    .regular ⟨.polynomial 23,[159,
    11,
    19,
    49,
    9],⟨areaIndex (0,5,6),true,(5513/31250)⟩⟩,
    .regular ⟨.polynomial 25,[36,
    14,
    139,
    132,
    38],⟨areaIndex (1,4,6),true,(22443/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,4,6),true,(22443/200000)⟩,
    ⟨areaIndex (0,5,6),true,(5513/31250)⟩,
    ⟨areaIndex (0,4,6),true,(87387/500000)⟩,
    ⟨areaIndex (0,4,9),true,(14957/125000)⟩,
    ⟨areaIndex (4,5,7),true,(46553/500000)⟩,
    ⟨areaIndex (3,5,7),true,(207273/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(206733/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(64031/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 26,[37,
    13,
    140,
    131,
    39],⟨areaIndex (1,5,6),true,(15691/125000)⟩⟩,
    .regular ⟨.polynomial 28,[89,
    36,
    31,
    48,
    42],⟨areaIndex (2,3,6),true,(105997/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[90,
    16,
    131,
    48,
    13],⟨areaIndex (2,4,7),true,(64927/500000)⟩⟩,
    .regular ⟨.polynomial 30,[134,
    48,
    91,
    16,
    42],⟨areaIndex (5,6,7),true,(547/4000)⟩⟩,
    .regular ⟨.polynomial 31,[51,
    17,
    40,
    0,
    15],⟨areaIndex (3,5,6),true,(10287/62500)⟩⟩,
    .support 4 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [23,
    189] ⟨areaIndex (0,3,9),true,(136609/1000000)⟩,
    .support 32 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    46] ⟨areaIndex (0,4,8),true,(142699/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[186,
    138,
    8,
    15,
    183,
    23],⟨areaIndex (2,6,8),true,(19289/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,6,8),true,(19289/125000)⟩,
    ⟨areaIndex (0,4,8),true,(142699/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(136609/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(10287/62500)⟩,
    ⟨areaIndex (5,6,7),true,(547/4000)⟩,
    ⟨areaIndex (2,4,7),true,(64927/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105997/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(15691/125000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[187,
    139,
    9,
    16,
    32,
    144,
    13],⟨areaIndex (3,6,7),true,(141193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[188,
    140,
    10,
    17,
    32,
    6,
    13],⟨areaIndex (4,6,7),true,(142807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[189,
    141,
    11,
    18,
    167,
    139,
    22],⟨areaIndex (6,7,8),true,(252883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[51,
    115,
    166,
    45,
    17,
    6,
    134],⟨areaIndex (3,5,9),false,(302739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[52,
    116,
    167,
    46,
    34,
    8,
    120],⟨areaIndex (5,7,9),false,(233903/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[53,
    117,
    168,
    47,
    174,
    24],⟨areaIndex (6,7,9),false,(67029/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[170,
    3,
    35,
    175,
    170],⟨areaIndex (0,6,8),false,(105231/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[171,
    4,
    36,
    176,
    190,
    144],⟨areaIndex (2,6,8),false,(414237/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,6,8),false,(414237/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(105231/200000)⟩,
    ⟨areaIndex (6,7,9),false,(67029/250000)⟩,
    ⟨areaIndex (5,7,9),false,(233903/500000)⟩,
    ⟨areaIndex (3,5,9),false,(302739/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252883/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142807/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(141193/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[172,
    5,
    37,
    177,
    186,
    20,
    132],⟨areaIndex (4,5,6),true,(93041/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[171,
    148,
    16,
    54,
    36,
    82,
    141],⟨areaIndex (3,6,8),true,(18219/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[163,
    8,
    159,
    18,
    36,
    145,
    61],⟨areaIndex (3,6,9),true,(67937/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[147,
    131,
    138,
    146,
    192,
    21,
    40],⟨areaIndex (0,6,9),true,(152889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[148,
    132,
    139,
    147,
    44,
    43,
    177],⟨areaIndex (0,7,9),true,(409267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[149,
    133,
    140,
    148,
    41,
    167,
    38],⟨areaIndex (1,5,9),true,(99743/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[150,
    134,
    141,
    149,
    32,
    156,
    38],⟨areaIndex (2,5,9),true,(169293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[151,
    135,
    142,
    150,
    21,
    156,
    15],⟨areaIndex (2,6,9),true,(53291/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,6,9),true,(53291/500000)⟩,
    ⟨areaIndex (2,5,9),true,(169293/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99743/500000)⟩,
    ⟨areaIndex (0,7,9),true,(409267/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152889/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(67937/500000)⟩,
    ⟨areaIndex (3,6,8),true,(18219/100000)⟩,
    ⟨areaIndex (4,5,6),true,(93041/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[152,
    136,
    143,
    151,
    19,
    7,
    37],⟨areaIndex (5,6,9),true,(37661/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[153,
    137,
    144,
    152,
    30,
    29,
    37],⟨areaIndex (5,7,9),true,(176827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[140,
    83,
    138,
    33,
    196,
    48,
    35],⟨areaIndex (0,5,9),true,(6993/50000)⟩⟩,
    .regular ⟨.polynomial 33,[200,
    35,
    25],⟨areaIndex (0,2,3),true,(15697/50000)⟩⟩,
    .regular ⟨.polynomial 34,[29,
    36,
    159],⟨areaIndex (0,2,5),true,(384359/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[202,
    190,
    20],⟨areaIndex (0,3,7),true,(327193/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[185,
    24,
    149],⟨areaIndex (0,3,8),true,(322609/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[33,
    192,
    21],⟨areaIndex (0,4,7),true,(410581/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,7),true,(410581/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(322609/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(327193/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(384359/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(15697/50000)⟩,
    ⟨areaIndex (0,5,9),true,(6993/50000)⟩,
    ⟨areaIndex (5,7,9),true,(176827/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(37661/250000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 35,[33,
    193,
    28],⟨areaIndex (0,5,7),true,(203083/500000)⟩⟩,
    .regular ⟨.polynomial 8,[188,
    13,
    137],⟨areaIndex (0,6,8),true,(338889/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[33,
    184,
    29],⟨areaIndex (1,3,5),true,(4789/12500)⟩⟩,
    .regular ⟨.polynomial 10,[185,
    175,
    17],⟨areaIndex (1,3,8),true,(36819/100000)⟩⟩,
    .regular ⟨.polynomial 37,[186,
    175,
    17],⟨areaIndex (1,3,9),true,(160937/500000)⟩⟩,
    .regular ⟨.polynomial 11,[175,
    15,
    143],⟨areaIndex (1,5,8),true,(192743/500000)⟩⟩,
    .regular ⟨.polynomial 12,[101,
    15,
    144],⟨areaIndex (2,5,8),true,(412031/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[151,
    46,
    96],⟨areaIndex (4,7,8),true,(388223/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,7,8),true,(388223/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(412031/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(192743/500000)⟩,
    ⟨areaIndex (1,3,9),true,(160937/500000)⟩,
    ⟨areaIndex (1,3,8),true,(36819/100000)⟩,
    ⟨areaIndex (1,3,5),true,(4789/12500)⟩,
    ⟨areaIndex (0,6,8),true,(338889/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(203083/500000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 15,[146,
    15,
    144],⟨areaIndex (5,6,8),true,(84161/250000)⟩⟩,
    .regular ⟨.polynomial 16,[147,
    15,
    98],⟨areaIndex (5,7,8),true,(109247/250000)⟩⟩,
    .regular ⟨.polynomial 17,[198,
    203,
    8],⟨areaIndex (6,7,8),false,(440149/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[15,
    4,
    14,
    108,
    218],⟨areaIndex (2,3,5),true,(23923/125000)⟩⟩,
    .regular ⟨.polynomial 1,[15,
    37,
    220,
    214,
    225],⟨areaIndex (0,5,8),true,(150529/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[221,
    149,
    200,
    37,
    30],⟨areaIndex (2,8,9),true,(149739/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[49,
    89,
    25,
    173,
    90],⟨areaIndex (4,7,9),true,(128063/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    2,
    16,
    14,
    203],⟨areaIndex (0,3,5),true,(206739/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,5),true,(206739/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(128063/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(149739/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150529/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(23923/125000)⟩,
    ⟨areaIndex (6,7,8),false,(440149/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(109247/250000)⟩,
    ⟨areaIndex (5,6,8),true,(84161/250000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 20,[18,
    6,
    15,
    169,
    204],⟨areaIndex (3,5,7),true,(51819/250000)⟩⟩,
    .regular ⟨.polynomial 40,[219,
    9,
    17,
    165,
    215],⟨areaIndex (4,5,7),true,(93107/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[23,
    3,
    29,
    165,
    37],⟨areaIndex (0,4,9),true,(119659/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[19,
    17,
    44,
    212,
    207],⟨areaIndex (0,4,6),true,(174777/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[213,
    11,
    18,
    48,
    9],⟨areaIndex (0,5,6),true,(176419/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[210,
    157,
    208,
    42,
    38],⟨areaIndex (7,8,9),true,(83581/500000)⟩⟩,
    .regular ⟨.polynomial 25,[91,
    69,
    194,
    187,
    38],⟨areaIndex (1,4,6),true,(14027/125000)⟩⟩,
    .regular ⟨.polynomial 26,[92,
    14,
    195,
    186,
    39],⟨areaIndex (1,5,6),true,(125529/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,5,6),true,(125529/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(14027/125000)⟩,
    ⟨areaIndex (7,8,9),true,(83581/500000)⟩,
    ⟨areaIndex (0,5,6),true,(176419/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174777/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119659/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93107/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(51819/250000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 27,[19,
    171,
    34,
    183,
    44],⟨areaIndex (1,4,9),true,(160171/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[145,
    38,
    33,
    48,
    43],⟨areaIndex (2,3,6),true,(105999/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[146,
    18,
    187,
    48,
    15],⟨areaIndex (2,4,7),true,(2029/15625)⟩⟩,
    .regular ⟨.polynomial 30,[190,
    48,
    147,
    18,
    43],⟨areaIndex (5,6,7),true,(136751/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[51,
    19,
    42,
    0,
    17],⟨areaIndex (3,5,6),true,(32919/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[245,
    211,
    234,
    244,
    10,
    4,
    188],⟨areaIndex (4,6,9),true,(107819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[241,
    193,
    9,
    70,
    30,
    3,
    12],⟨areaIndex (4,6,7),true,(142809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[242,
    194,
    10,
    71,
    220,
    192,
    21],⟨areaIndex (6,7,8),true,(63221/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8),true,(63221/250000)⟩,
    ⟨areaIndex (4,6,7),true,(142809/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107819/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(32919/200000)⟩,
    ⟨areaIndex (5,6,7),true,(136751/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(2029/15625)⟩,
    ⟨areaIndex (2,3,6),true,(105999/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(160171/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[49,
    168,
    219,
    44,
    237,
    235],⟨areaIndex (0,3,9),false,(21537/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[50,
    169,
    220,
    45,
    17,
    4,
    188],⟨areaIndex (3,5,9),false,(302737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[51,
    170,
    221,
    46,
    33,
    6,
    174],⟨areaIndex (5,7,9),false,(467803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[223,
    3,
    33,
    228,
    223],⟨areaIndex (0,6,8),false,(263077/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[224,
    4,
    34,
    229,
    243,
    197],⟨areaIndex (2,6,8),false,(82847/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[214,
    6,
    210,
    14,
    32,
    196,
    112],⟨areaIndex (3,6,9),true,(1087/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[198,
    182,
    189,
    197,
    243,
    18,
    36],⟨areaIndex (0,6,9),true,(15289/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[199,
    183,
    190,
    198,
    41,
    39,
    228],⟨areaIndex (0,7,9),true,(102317/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,7,9),true,(102317/250000)⟩,
    ⟨areaIndex (0,6,9),true,(15289/100000)⟩,
    ⟨areaIndex (3,6,9),true,(1087/8000)⟩,
    ⟨areaIndex (2,6,8),false,(82847/200000)⟩,
    ⟨areaIndex (0,6,8),false,(263077/500000)⟩,
    ⟨areaIndex (5,7,9),false,(467803/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(302737/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(21537/50000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[200,
    184,
    191,
    199,
    37,
    218,
    34],⟨areaIndex (1,5,9),true,(3117/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[201,
    185,
    192,
    200,
    29,
    207,
    34],⟨areaIndex (2,5,9),true,(84647/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[202,
    186,
    193,
    201,
    13,
    57,
    33],⟨areaIndex (5,6,9),true,(30129/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[203,
    187,
    194,
    202,
    26,
    25,
    33],⟨areaIndex (5,7,9),true,(44207/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[190,
    22,
    188,
    29,
    246,
    43,
    31],⟨areaIndex (0,5,9),true,(69931/500000)⟩⟩,
    .regular ⟨.polynomial 33,[250,
    85,
    19],⟨areaIndex (0,2,3),true,(156971/500000)⟩⟩,
    .regular ⟨.polynomial 34,[25,
    86,
    209],⟨areaIndex (0,2,5),true,(192181/500000)⟩⟩,
    .regular ⟨.polynomial 7,[27,
    240,
    16],⟨areaIndex (0,4,7),true,(205293/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,7),true,(205293/500000)⟩,
    ⟨areaIndex (0,2,5),true,(192181/500000)⟩,
    ⟨areaIndex (0,2,3),true,(156971/500000)⟩,
    ⟨areaIndex (0,5,9),true,(69931/500000)⟩,
    ⟨areaIndex (5,7,9),true,(44207/250000)⟩,
    ⟨areaIndex (5,6,9),true,(30129/200000)⟩,
    ⟨areaIndex (2,5,9),true,(84647/500000)⟩,
    ⟨areaIndex (1,5,9),true,(3117/15625)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 35,[27,
    241,
    20],⟨areaIndex (0,5,7),true,(40617/100000)⟩⟩,
    .regular ⟨.polynomial 8,[236,
    10,
    185],⟨areaIndex (0,6,8),true,(33889/100000)⟩⟩,
    .regular ⟨.polynomial 36,[26,
    232,
    21],⟨areaIndex (1,3,5),true,(95781/250000)⟩⟩,
    .regular ⟨.polynomial 37,[233,
    222,
    13],⟨areaIndex (1,3,9),true,(103/320)⟩⟩,
    .regular ⟨.polynomial 11,[222,
    11,
    190],⟨areaIndex (1,5,8),true,(24093/62500)⟩⟩,
    .regular ⟨.polynomial 12,[39,
    11,
    191],⟨areaIndex (2,5,8),true,(412033/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[198,
    24,
    190],⟨areaIndex (4,6,8),true,(293819/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[199,
    40,
    33],⟨areaIndex (4,7,8),true,(15529/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,7,8),true,(15529/40000)⟩,
    ⟨areaIndex (4,6,8),true,(293819/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(412033/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(24093/62500)⟩,
    ⟨areaIndex (1,3,9),true,(103/320)⟩,
    ⟨areaIndex (1,3,5),true,(95781/250000)⟩,
    ⟨areaIndex (0,6,8),true,(33889/100000)⟩,
    ⟨areaIndex (0,5,7),true,(40617/100000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 15,[194,
    13,
    192],⟨areaIndex (5,6,8),true,(67329/200000)⟩⟩,
    .regular ⟨.polynomial 16,[195,
    13,
    35],⟨areaIndex (5,7,8),true,(43699/100000)⟩⟩,
    .regular ⟨.polynomial 17,[246,
    251,
    8],⟨areaIndex (6,7,8),false,(110037/250000)⟩⟩,
    .regular ⟨.polynomial 0,[13,
    5,
    12,
    156,
    266],⟨areaIndex (2,3,5),true,(95693/500000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    85,
    268,
    262,
    273],⟨areaIndex (0,5,8),true,(15053/100000)⟩⟩,
    .regular ⟨.polynomial 19,[42,
    136,
    21,
    220,
    28],⟨areaIndex (4,7,9),true,(2001/15625)⟩⟩,
    .regular ⟨.polynomial 20,[64,
    4,
    13,
    215,
    250],⟨areaIndex (3,5,7),true,(207277/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[265,
    7,
    15,
    211,
    261],⟨areaIndex (4,5,7),true,(23277/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,7),true,(23277/250000)⟩,
    ⟨areaIndex (3,5,7),true,(207277/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(2001/15625)⟩,
    ⟨areaIndex (0,5,8),true,(15053/100000)⟩,
    ⟨areaIndex (2,3,5),true,(95693/500000)⟩,
    ⟨areaIndex (6,7,8),false,(110037/250000)⟩,
    ⟨areaIndex (5,7,8),true,(43699/100000)⟩,
    ⟨areaIndex (5,6,8),true,(67329/200000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 21,[19,
    2,
    24,
    211,
    29],⟨areaIndex (0,4,9),true,(5983/50000)⟩⟩,
    .regular ⟨.polynomial 22,[17,
    15,
    90,
    258,
    253],⟨areaIndex (0,4,6),true,(174779/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[259,
    9,
    16,
    38,
    7],⟨areaIndex (0,5,6),true,(176421/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[136,
    12,
    239,
    232,
    30],⟨areaIndex (1,4,6),true,(112217/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[16,
    215,
    27,
    227,
    34],⟨areaIndex (1,4,9),true,(160173/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[189,
    13,
    230,
    38,
    10],⟨areaIndex (2,4,7),true,(129857/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[233,
    38,
    190,
    13,
    33],⟨areaIndex (5,6,7),true,(8547/62500)⟩⟩,
    .support 4 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [19,
    287] ⟨areaIndex (0,3,9),true,(13661/100000)⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,9),true,(13661/100000)⟩,
    ⟨areaIndex (5,6,7),true,(8547/62500)⟩,
    ⟨areaIndex (2,4,7),true,(129857/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(160173/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(112217/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176421/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174779/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(5983/50000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.support 32 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [17,
    36] ⟨areaIndex (0,4,8),true,(1427/10000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[289,
    255,
    278,
    288,
    8,
    4,
    232],⟨areaIndex (4,6,9),true,(5391/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[285,
    237,
    7,
    114,
    76,
    242,
    11],⟨areaIndex (3,6,7),true,(70597/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[286,
    238,
    8,
    115,
    27,
    5,
    11],⟨areaIndex (4,6,7),true,(142811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[40,
    212,
    263,
    37,
    78,
    1,
    229],⟨areaIndex (3,7,9),true,(142913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[41,
    213,
    264,
    38,
    28,
    6,
    217],⟨areaIndex (5,7,9),false,(233901/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[266,
    46,
    28,
    271,
    285,
    239],⟨areaIndex (2,6,8),false,(207117/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[256,
    3,
    252,
    11,
    27,
    238,
    2],⟨areaIndex (3,6,9),true,(33969/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,6,9),true,(33969/250000)⟩,
    ⟨areaIndex (2,6,8),false,(207117/500000)⟩,
    ⟨areaIndex (5,7,9),false,(233901/500000)⟩,
    ⟨areaIndex (3,7,9),true,(142913/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142811/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70597/500000)⟩,
    ⟨areaIndex (4,6,9),true,(5391/50000)⟩,
    ⟨areaIndex (0,4,8),true,(1427/10000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[240,
    224,
    231,
    239,
    82,
    32,
    269],⟨areaIndex (0,7,9),true,(409269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[241,
    225,
    232,
    240,
    30,
    259,
    28],⟨areaIndex (1,5,9),true,(199489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[242,
    226,
    233,
    241,
    22,
    248,
    28],⟨areaIndex (2,5,9),true,(33859/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[243,
    227,
    234,
    242,
    20,
    19,
    25],⟨areaIndex (5,7,9),true,(17683/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[230,
    62,
    228,
    22,
    286,
    35,
    23],⟨areaIndex (0,5,9),true,(139863/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[18,
    125,
    248],⟨areaIndex (0,2,5),true,(96091/250000)⟩⟩,
    .regular ⟨.polynomial 5,[291,
    279,
    11],⟨areaIndex (0,3,7),true,(163597/500000)⟩⟩,
    .regular ⟨.polynomial 6,[274,
    15,
    238],⟨areaIndex (0,3,8),true,(32261/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,3,8),true,(32261/100000)⟩,
    ⟨areaIndex (0,3,7),true,(163597/500000)⟩,
    ⟨areaIndex (0,2,5),true,(96091/250000)⟩,
    ⟨areaIndex (0,5,9),true,(139863/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(17683/100000)⟩,
    ⟨areaIndex (2,5,9),true,(33859/200000)⟩,
    ⟨areaIndex (1,5,9),true,(199489/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409269/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 7,[22,
    281,
    12],⟨areaIndex (0,4,7),true,(41059/100000)⟩⟩,
    .regular ⟨.polynomial 35,[22,
    282,
    18],⟨areaIndex (0,5,7),true,(406173/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[272,
    261,
    10],⟨areaIndex (1,3,9),true,(80469/250000)⟩⟩,
    .regular ⟨.polynomial 11,[261,
    9,
    229],⟨areaIndex (1,5,8),true,(385489/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[78,
    9,
    230],⟨areaIndex (2,5,8),true,(206017/500000)⟩⟩,
    .regular ⟨.polynomial 13,[237,
    19,
    229],⟨areaIndex (4,6,8),true,(14691/50000)⟩⟩,
    .regular ⟨.polynomial 14,[238,
    32,
    72],⟨areaIndex (4,7,8),true,(194113/500000)⟩⟩,
    .regular ⟨.polynomial 16,[233,
    11,
    73],⟨areaIndex (5,7,8),true,(6828/15625)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,7,8),true,(6828/15625)⟩,
    ⟨areaIndex (4,7,8),true,(194113/500000)⟩,
    ⟨areaIndex (4,6,8),true,(14691/50000)⟩,
    ⟨areaIndex (2,5,8),true,(206017/500000)⟩,
    ⟨areaIndex (1,5,8),true,(385489/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80469/250000)⟩,
    ⟨areaIndex (0,5,7),true,(406173/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(41059/100000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 1,[10,
    23,
    304,
    298,
    309],⟨areaIndex (0,5,8),true,(150531/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[32,
    20,
    16,
    256,
    64],⟨areaIndex (4,7,9),true,(25613/200000)⟩⟩,
    .regular ⟨.polynomial 39,[11,
    1,
    10,
    8,
    286],⟨areaIndex (0,3,5),true,(206743/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[12,
    3,
    9,
    252,
    287],⟨areaIndex (3,5,7),true,(207279/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[302,
    5,
    11,
    248,
    298],⟨areaIndex (4,5,7),true,(93109/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[16,
    3,
    20,
    248,
    23],⟨areaIndex (0,4,9),true,(119661/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[13,
    52,
    29,
    295,
    290],⟨areaIndex (0,4,6),true,(174781/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[296,
    46,
    53,
    32,
    44],⟨areaIndex (0,5,6),true,(88211/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,6),true,(88211/500000)⟩,
    ⟨areaIndex (0,4,6),true,(174781/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119661/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93109/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(207279/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(206743/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(25613/200000)⟩,
    ⟨areaIndex (0,5,8),true,(150531/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 29,[224,
    9,
    265,
    28,
    45],⟨areaIndex (2,4,7),true,(64929/500000)⟩⟩,
    .regular ⟨.polynomial 30,[268,
    73,
    225,
    48,
    26],⟨areaIndex (5,6,7),true,(136753/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    49,
    120,
    0,
    47],⟨areaIndex (3,5,6),true,(164597/1000000)⟩⟩,
    .support 32 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [13,
    71] ⟨areaIndex (0,4,8),true,(142701/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[319,
    271,
    4,
    148,
    19,
    3,
    7],⟨areaIndex (4,6,7),true,(35703/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[73,
    245,
    296,
    70,
    10,
    2,
    264],⟨areaIndex (3,5,9),false,(60547/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[74,
    246,
    297,
    71,
    20,
    4,
    250],⟨areaIndex (5,7,9),false,(467801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[299,
    79,
    61,
    304,
    313,
    10,
    259],⟨areaIndex (4,5,6),true,(46521/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,5,6),true,(46521/500000)⟩,
    ⟨areaIndex (5,7,9),false,(467801/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(60547/200000)⟩,
    ⟨areaIndex (4,6,7),true,(35703/250000)⟩,
    ⟨areaIndex (0,4,8),true,(142701/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164597/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136753/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64929/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[272,
    256,
    263,
    271,
    317,
    9,
    62],⟨areaIndex (0,6,9),true,(152891/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[273,
    257,
    264,
    272,
    26,
    24,
    302],⟨areaIndex (0,7,9),true,(409271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[274,
    258,
    265,
    273,
    7,
    2,
    57],⟨areaIndex (5,6,9),true,(75323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[275,
    259,
    266,
    274,
    15,
    14,
    19],⟨areaIndex (5,7,9),true,(176831/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[13,
    309,
    7],⟨areaIndex (0,4,7),true,(410593/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    310,
    11],⟨areaIndex (0,5,7),true,(16247/40000)⟩⟩,
    .regular ⟨.polynomial 8,[305,
    5,
    254],⟨areaIndex (0,6,8),true,(338891/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[263,
    21,
    97],⟨areaIndex (4,7,8),true,(388227/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,7,8),true,(388227/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338891/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(16247/40000)⟩,
    ⟨areaIndex (0,4,7),true,(410593/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(176831/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75323/500000)⟩,
    ⟨areaIndex (0,7,9),true,(409271/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152891/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 15,[258,
    5,
    256],⟨areaIndex (5,6,8),true,(168323/500000)⟩⟩,
    .regular ⟨.polynomial 16,[259,
    5,
    99],⟨areaIndex (5,7,8),true,(436993/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[310,
    315,
    3],⟨areaIndex (6,7,8),false,(440147/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[21,
    46,
    9,
    282,
    90],⟨areaIndex (4,7,9),true,(64033/500000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    5,
    16,
    317,
    312],⟨areaIndex (0,4,6),true,(174783/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[318,
    4,
    6,
    19,
    2],⟨areaIndex (0,5,6),true,(176423/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[195,
    5,
    298,
    289,
    47],⟨areaIndex (1,5,6),true,(125531/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[247,
    7,
    288,
    18,
    4],⟨areaIndex (2,4,7),true,(129859/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,7),true,(129859/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(125531/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176423/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174783/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(64033/500000)⟩,
    ⟨areaIndex (6,7,8),false,(440147/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436993/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(168323/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 31,[53,
    7,
    142,
    22,
    5],⟨areaIndex (3,5,6),true,(82299/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[340,
    292,
    3,
    169,
    12,
    1,
    28],⟨areaIndex (4,6,7),true,(142813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[318,
    98,
    11,
    323,
    337,
    291],⟨areaIndex (2,6,8),false,(414233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[277,
    109,
    275,
    7,
    333,
    13,
    34],⟨areaIndex (0,5,9),true,(17483/125000)⟩⟩,
    .regular ⟨.polynomial 34,[6,
    172,
    295],⟨areaIndex (0,2,5),true,(192183/500000)⟩⟩,
    .regular ⟨.polynomial 7,[8,
    326,
    3],⟨areaIndex (0,4,7),true,(102649/250000)⟩⟩,
    .regular ⟨.polynomial 35,[8,
    327,
    28],⟨areaIndex (0,5,7),true,(12693/31250)⟩⟩,
    .regular ⟨.polynomial 36,[8,
    317,
    6],⟨areaIndex (1,3,5),true,(383129/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,3,5),true,(383129/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(12693/31250)⟩,
    ⟨areaIndex (0,4,7),true,(102649/250000)⟩,
    ⟨areaIndex (0,2,5),true,(192183/500000)⟩,
    ⟨areaIndex (0,5,9),true,(17483/125000)⟩,
    ⟨areaIndex (2,6,8),false,(414233/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142813/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(82299/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 14,[280,
    12,
    114],⟨areaIndex (4,7,8),true,(97057/250000)⟩⟩,
    .regular ⟨.polynomial 1,[4,
    29,
    345,
    339,
    350],⟨areaIndex (0,5,8),true,(37633/250000)⟩⟩,
    .regular ⟨.polynomial 40,[340,
    1,
    4,
    286,
    336],⟨areaIndex (4,5,7),true,(9311/100000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    15,
    25,
    286,
    28],⟨areaIndex (0,4,9),true,(119663/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    21,
    32,
    333,
    328],⟨areaIndex (0,4,6),true,(2731/15625)⟩⟩,
    .regular ⟨.polynomial 25,[210,
    47,
    313,
    306,
    10],⟨areaIndex (1,4,6),true,(56109/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[353,
    305,
    16,
    182,
    8,
    14,
    3],⟨areaIndex (4,6,7),true,(71407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[320,
    0,
    316,
    1,
    52,
    302,
    66],⟨areaIndex (3,6,9),true,(135877/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,6,9),true,(135877/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71407/500000)⟩,
    ⟨areaIndex (1,4,6),true,(56109/500000)⟩,
    ⟨areaIndex (0,4,6),true,(2731/15625)⟩,
    ⟨areaIndex (0,4,9),true,(119663/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(9311/100000)⟩,
    ⟨areaIndex (0,5,8),true,(37633/250000)⟩,
    ⟨areaIndex (4,7,8),true,(97057/250000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[304,
    288,
    295,
    303,
    349,
    3,
    25],⟨areaIndex (0,6,9),true,(38223/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[305,
    289,
    296,
    304,
    58,
    11,
    334],⟨areaIndex (0,7,9),true,(51159/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[306,
    290,
    297,
    305,
    10,
    324,
    54],⟨areaIndex (1,5,9),true,(19949/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[307,
    291,
    298,
    306,
    47,
    8,
    25],⟨areaIndex (5,7,9),true,(2763/15625)⟩⟩,
    .regular ⟨.polynomial 7,[7,
    341,
    5],⟨areaIndex (0,4,7),true,(205299/500000)⟩⟩,
    .regular ⟨.polynomial 8,[336,
    4,
    285],⟨areaIndex (0,6,8),true,(84723/250000)⟩⟩,
    .regular ⟨.polynomial 37,[332,
    321,
    6],⟨areaIndex (1,3,9),true,(321877/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[321,
    4,
    289],⟨areaIndex (1,5,8),true,(38549/100000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,5,8),true,(38549/100000)⟩,
    ⟨areaIndex (1,3,9),true,(321877/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84723/250000)⟩,
    ⟨areaIndex (0,4,7),true,(205299/500000)⟩,
    ⟨areaIndex (5,7,9),true,(2763/15625)⟩,
    ⟨areaIndex (1,5,9),true,(19949/100000)⟩,
    ⟨areaIndex (0,7,9),true,(51159/125000)⟩,
    ⟨areaIndex (0,6,9),true,(38223/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 16,[290,
    4,
    130],⟨areaIndex (5,7,8),true,(218497/500000)⟩⟩,
    .regular ⟨.polynomial 17,[341,
    346,
    3],⟨areaIndex (6,7,8),false,(220073/500000)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    77,
    8,
    313,
    121],⟨areaIndex (4,7,9),true,(128067/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[68,
    2,
    20,
    308,
    343],⟨areaIndex (3,5,7),true,(2591/12500)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    6,
    48,
    349,
    344],⟨areaIndex (0,4,6),true,(34957/200000)⟩⟩,
    .regular ⟨.polynomial 23,[350,
    36,
    7,
    51,
    3],⟨areaIndex (0,5,6),true,(22053/125000)⟩⟩,
    .regular ⟨.polynomial 27,[7,
    305,
    11,
    317,
    48],⟨areaIndex (1,4,9),true,(6407/40000)⟩⟩,
    .regular ⟨.polynomial 29,[279,
    22,
    320,
    16,
    5],⟨areaIndex (2,4,7),true,(6493/50000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,4,7),true,(6493/50000)⟩,
    ⟨areaIndex (1,4,9),true,(6407/40000)⟩,
    ⟨areaIndex (0,5,6),true,(22053/125000)⟩,
    ⟨areaIndex (0,4,6),true,(34957/200000)⟩,
    ⟨areaIndex (3,5,7),true,(2591/12500)⟩,
    ⟨areaIndex (4,7,9),true,(128067/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(220073/500000)⟩,
    ⟨areaIndex (5,7,8),true,(218497/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.support 4 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [9,
    376] ⟨areaIndex (0,3,9),true,(136611/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[377,
    343,
    366,
    376,
    21,
    2,
    320],⟨areaIndex (4,6,9),true,(107821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[373,
    325,
    4,
    202,
    13,
    2,
    23],⟨areaIndex (4,6,7),true,(28563/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[374,
    326,
    5,
    203,
    352,
    324,
    10],⟨areaIndex (6,7,8),true,(50577/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[128,
    300,
    351,
    19,
    357,
    10],⟨areaIndex (6,7,9),false,(268113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[353,
    1,
    15,
    358,
    353],⟨areaIndex (0,6,8),false,(526153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[354,
    2,
    16,
    359,
    373,
    327],⟨areaIndex (2,6,8),false,(51779/125000)⟩⟩,
    .regular ⟨.polynomial 6,[354,
    6,
    318],⟨areaIndex (0,3,8),true,(322611/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,8),true,(322611/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(51779/125000)⟩,
    ⟨areaIndex (0,6,8),false,(526153/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(268113/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(50577/200000)⟩,
    ⟨areaIndex (4,6,7),true,(28563/200000)⟩,
    ⟨areaIndex (4,6,9),true,(107821/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(136611/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 7,[11,
    361,
    5],⟨areaIndex (0,4,7),true,(2053/5000)⟩⟩,
    .regular ⟨.polynomial 35,[11,
    362,
    63],⟨areaIndex (0,5,7),true,(406177/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[314,
    8,
    306],⟨areaIndex (4,6,8),true,(293821/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[379,
    324,
    3,
    332,
    359],⟨areaIndex (2,3,8),true,(122983/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[3,
    22,
    64,
    365,
    360],⟨areaIndex (0,4,6),true,(87393/500000)⟩⟩,
    .regular ⟨.polynomial 24,[362,
    309,
    360,
    9,
    7],⟨areaIndex (7,8,9),true,(167163/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[294,
    30,
    182,
    99,
    9],⟨areaIndex (2,3,6),true,(53001/500000)⟩⟩,
    .regular ⟨.polynomial 30,[338,
    11,
    295,
    54,
    8],⟨areaIndex (5,6,7),true,(68377/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (5,6,7),true,(68377/500000)⟩,
    ⟨areaIndex (2,3,6),true,(53001/500000)⟩,
    ⟨areaIndex (7,8,9),true,(167163/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(87393/500000)⟩,
    ⟨areaIndex (2,3,8),true,(122983/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293821/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406177/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(2053/5000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 31,[101,
    55,
    190,
    0,
    22],⟨areaIndex (3,5,6),true,(164599/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[11,
    313,
    364,
    32,
    382,
    380],⟨areaIndex (0,3,9),false,(430739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[12,
    314,
    365,
    33,
    8,
    2,
    318],⟨areaIndex (5,7,9),false,(467799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[365,
    342,
    52,
    248,
    175,
    7,
    335],⟨areaIndex (3,6,8),true,(182191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[340,
    324,
    331,
    339,
    93,
    11,
    369],⟨areaIndex (0,7,9),true,(409273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[341,
    325,
    332,
    340,
    6,
    346,
    205],⟨areaIndex (2,6,9),true,(106583/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[387,
    222,
    7],⟨areaIndex (0,2,3),true,(62789/200000)⟩⟩,
    .regular ⟨.polynomial 7,[10,
    376,
    20],⟨areaIndex (0,4,7),true,(410601/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,7),true,(410601/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(62789/200000)⟩,
    ⟨areaIndex (2,6,9),true,(106583/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409273/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(182191/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(467799/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(430739/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164599/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 35,[26,
    377,
    8],⟨areaIndex (0,5,7),true,(203089/500000)⟩⟩,
    .regular ⟨.polynomial 36,[58,
    367,
    8],⟨areaIndex (1,3,5),true,(38313/100000)⟩⟩,
    .regular ⟨.polynomial 10,[368,
    358,
    6],⟨areaIndex (1,3,8),true,(368191/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[325,
    39,
    13],⟨areaIndex (5,7,8),true,(87399/200000)⟩⟩,
    .regular ⟨.polynomial 39,[101,
    50,
    20,
    3,
    376],⟨areaIndex (0,3,5),true,(103373/500000)⟩⟩,
    .regular ⟨.polynomial 21,[57,
    34,
    8,
    336,
    10],⟨areaIndex (0,4,9),true,(7479/62500)⟩⟩,
    .regular ⟨.polynomial 23,[383,
    69,
    40,
    14,
    36],⟨areaIndex (0,5,6),true,(7057/40000)⟩⟩,
    .regular ⟨.polynomial 34,[0,
    231,
    354],⟨areaIndex (0,2,5),true,(24023/62500)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,2,5),true,(24023/62500)⟩,
    ⟨areaIndex (0,5,6),true,(7057/40000)⟩,
    ⟨areaIndex (0,4,9),true,(7479/62500)⟩,
    ⟨areaIndex (0,3,5),true,(103373/500000)⟩,
    ⟨areaIndex (5,7,8),true,(87399/200000)⟩,
    ⟨areaIndex (1,3,8),true,(368191/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(38313/100000)⟩,
    ⟨areaIndex (0,5,7),true,(203089/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 35,[1,
    385,
    16],⟨areaIndex (0,5,7),true,(406179/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[3,
    116,
    12,
    352,
    15],⟨areaIndex (4,7,9),true,(32017/250000)⟩⟩,
    .regular ⟨.polynomial 14,[338,
    0,
    20],⟨areaIndex (4,7,8),true,(388231/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[397,
    0,
    11,
    343,
    393],⟨areaIndex (4,5,7),true,(93111/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[316,
    1,
    357,
    33,
    42],⟨areaIndex (2,4,7),true,(129861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[408,
    360,
    6,
    237,
    13,
    0,
    1],⟨areaIndex (4,6,7),true,(4463/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[386,
    34,
    48,
    391,
    400,
    2,
    346],⟨areaIndex (4,5,6),true,(93043/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[359,
    343,
    350,
    358,
    22,
    0,
    78],⟨areaIndex (5,6,9),true,(150647/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,6,9),true,(150647/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93043/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(4463/31250)⟩,
    ⟨areaIndex (2,4,7),true,(129861/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93111/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388231/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(32017/250000)⟩,
    ⟨areaIndex (0,5,7),true,(406179/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[360,
    344,
    351,
    359,
    44,
    4,
    12],⟨areaIndex (5,7,9),true,(176833/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[28,
    394,
    3],⟨areaIndex (0,4,7),true,(205301/500000)⟩⟩,
    .regular ⟨.polynomial 15,[340,
    2,
    338],⟨areaIndex (5,6,8),true,(336647/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[341,
    2,
    29],⟨areaIndex (5,7,8),true,(109249/250000)⟩⟩,
    .regular ⟨.polynomial 20,[117,
    0,
    11,
    357,
    392],⟨areaIndex (3,5,7),true,(207281/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[3,
    55,
    97,
    398,
    393],⟨areaIndex (0,4,6),true,(174787/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[0,
    399,
    8],⟨areaIndex (0,4,7),true,(410603/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,7),true,(410603/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174787/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(207281/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(109249/250000)⟩,
    ⟨areaIndex (5,6,8),true,(336647/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205301/500000)⟩,
    ⟨areaIndex (5,7,9),true,(176833/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def bounds : List Endpoint := state42

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage150Coordinates.final_holds S ht hg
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
  exact h43

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,9),true,(93011/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,6),true,(128771/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound447 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(114943/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound692 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,7,9),true,(142913/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound719 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(163597/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound736 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(206017/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound761 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(142701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound833 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,9),true,(17483/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound847 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,8),true,(37633/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound862 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(38223/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound868 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(84723/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound873 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(321877/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound875 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(38549/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound897 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),false,(526153/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound924 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(293821/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound926 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(122983/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound930 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(167163/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound933 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(68377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound935 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),true,(164599/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound948 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),false,(467799/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound951 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(182191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound953 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,9),true,(106583/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound954 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(62789/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound961 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(38313/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound962 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(368191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound969 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,5),true,(103373/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound970 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(7479/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound971 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,6),true,(7057/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound982 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(24023/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound983 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(406179/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound990 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(388231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound991 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,7),true,(93111/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound993 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(4463/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound996 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,6),true,(93043/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1001 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(336647/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1002 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(109249/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1004 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,7),true,(207281/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1005 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(174787/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1008 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(410603/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Areas
