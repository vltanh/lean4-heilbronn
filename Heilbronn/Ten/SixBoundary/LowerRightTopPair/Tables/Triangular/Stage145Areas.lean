module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage137Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 145 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Areas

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

theorem previous137 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context50.given := by
  have hn : Context50.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),false,(45198631089/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,2) true false [((-1),[0,1]),
    ((1),[0,2])] (45198631089/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(161152403/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (161152403/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound10 S ht (previous137 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(75360301/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (75360301/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(132517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound14 S ht (previous137 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(34881/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound16 S ht (previous137 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(310083/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound18 S ht (previous137 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound20 S ht (previous137 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(749698679/800000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (749698679/800000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(310169/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound36 S ht (previous137 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(279909/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (279909/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(2297/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound40 S ht (previous137 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(170957/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound46 S ht (previous137 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(11337/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound48 S ht (previous137 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(64807/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound52 S ht (previous137 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound54 S ht (previous137 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(29893/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound58 S ht (previous137 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(61133121961/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (61133121961/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(6159/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound64 S ht (previous137 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(160671/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound68 S ht (previous137 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(152319/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound74 S ht (previous137 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(76183/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound82 S ht (previous137 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(68213/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound92 S ht (previous137 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (694294634193/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(155253/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound94 S ht (previous137 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),false,(233405545611/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,7) false false [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5])] (233405545611/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(17351/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound112 S ht (previous137 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(11631/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound130 S ht (previous137 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (32049300591/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52109/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound154 S ht (previous137 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(46547/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound160 S ht (previous137 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124831/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound206 S ht (previous137 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(140863/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound208 S ht (previous137 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(51721/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound222 S ht (previous137 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(64899/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound230 S ht (previous137 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage145Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(64899/500000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (5,6,9),true,(51721/500000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,6,8),true,(140863/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124831/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(46547/500000)⟩,
    ⟨areaIndex (2,5,9),true,(52109/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(11631/125000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(17351/125000)⟩,
    ⟨areaIndex (1,5,7),false,(233405545611/250000000000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(155253/500000)⟩,
    ⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(68213/200000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,2,9),true,(76183/250000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(152319/500000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(160671/500000)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(6159/62500)⟩,
    ⟨areaIndex (0,6,8),false,(61133121961/100000000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(29893/250000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(157807/500000)⟩,
    ⟨areaIndex (0,5,6),true,(64807/500000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(11337/100000)⟩,
    ⟨areaIndex (0,4,7),true,(170957/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(2297/20000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,7),false,(279909/500000)⟩,
    ⟨areaIndex (0,3,7),true,(310169/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(749698679/800000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(157807/500000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(310083/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(34881/125000)⟩,
    ⟨areaIndex (0,1,9),true,(132517/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(75360301/100000000)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(161152403/250000000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),false,(45198631089/100000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,3,8) 9
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (0,6,8) 9
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (1,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (2,5,8) 9
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .fan (5,6,8) 9
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨0,2,3,5,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨8,0,3,4,7⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,0,5,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨8,0,3,5,7⟩
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨8,0,4,5,7⟩
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def terms18 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation19 : Relation := .affine (0,1,8,9)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,2,3,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,2,4,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,2,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,6,7)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,4,6,7)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,5,6,7)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,6,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,2,5,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,2,6,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,3,5,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,3,6,8)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,5,8,9)
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .affine (2,5,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (4,7,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (5,6,8,9)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (5,7,8,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .fan (0,7,8) 6
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨0,1,7,8,9⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨2,0,3,5,8⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause41 : Clause := [(relation41.index facts false).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨6,0,4,7,8⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def terms46 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause46 : Clause := [(terms46.index facts).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause47 : Clause := [(terms47.index facts).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause48 : Clause := [(terms48.index facts).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause49 : Clause := [(terms49.index facts).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .affine (0,3,8,9)
def clause50 : Clause := [(relation50.index facts true).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 :=
  UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel)

def relation51 : Relation := .affine (4,6,8,9)
def clause51 : Clause := [(relation51.index facts true).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel)

def relation52 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause52 : Clause := [(relation52.index facts true).getD []]
theorem clause52_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause52 :=
  UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel)

def relation53 : Relation := .plucker ⟨6,0,2,5,8⟩
def clause53 : Clause := [(relation53.index facts true).getD []]
theorem clause53_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause53 :=
  UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel)

def relation54 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause54 : Clause := [(relation54.index facts true).getD []]
theorem clause54_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause54 :=
  UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel)

def relation55 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause55 : Clause := [(relation55.index facts true).getD []]
theorem clause55_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause55 :=
  UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel)

def relation56 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause56 : Clause := [(relation56.index facts true).getD []]
theorem clause56_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause56 :=
  UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel)

def relation57 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause57 : Clause := [(relation57.index facts false).getD []]
theorem clause57_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause57 :=
  UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel)

def relation58 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause58 : Clause := [(relation58.index facts false).getD []]
theorem clause58_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause58 :=
  UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel)

def relation59 : Relation := .affine (0,7,8,9)
def clause59 : Clause := [(relation59.index facts true).getD []]
theorem clause59_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause59 :=
  UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel)

def relation60 : Relation := .affine (1,6,7,9)
def clause60 : Clause := [(relation60.index facts true).getD []]
theorem clause60_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause60 :=
  UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel)

def relation61 : Relation := .plucker ⟨9,0,1,7,8⟩
def clause61 : Clause := [(relation61.index facts true).getD []]
theorem clause61_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause61 :=
  UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel)

def relation62 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause62 : Clause := [(relation62.index facts true).getD []]
theorem clause62_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause62 :=
  UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel)

def relation63 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause63 : Clause := [(relation63.index facts true).getD []]
theorem clause63_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause63 :=
  UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel)

def relation64 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause64 : Clause := [(relation64.index facts false).getD []]
theorem clause64_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause64 :=
  UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel)

def relation65 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause65 : Clause := [(relation65.index facts false).getD []]
theorem clause65_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause65 :=
  UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel)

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
    clause65]

def steps0 : List Step := [.regular ⟨.polynomial 0,[80,
    33,
    53],⟨areaIndex (0,1,8),true,(318517/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[69,
    16,
    54],⟨areaIndex (0,3,8),true,(6017/20000)⟩⟩,
    .regular ⟨.polynomial 2,[59,
    2,
    55],⟨areaIndex (0,6,8),true,(4446/15625)⟩⟩,
    .regular ⟨.polynomial 3,[40,
    5,
    36],⟨areaIndex (1,5,8),true,(40601/125000)⟩⟩,
    .regular ⟨.polynomial 4,[29,
    6,
    26],⟨areaIndex (2,5,8),true,(145109/500000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    5,
    7],⟨areaIndex (5,6,8),true,(144721/500000)⟩⟩,
    .regular ⟨.polynomial 6,[95,
    29,
    80,
    55,
    54],⟨areaIndex (0,2,7),true,(20099/200000)⟩⟩,
    .regular ⟨.polynomial 7,[86,
    68,
    83,
    5,
    80],⟨areaIndex (0,3,5),true,(16127/125000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,5),true,(16127/125000)⟩,
    ⟨areaIndex (0,2,7),true,(20099/200000)⟩,
    ⟨areaIndex (5,6,8),true,(144721/500000)⟩,
    ⟨areaIndex (2,5,8),true,(145109/500000)⟩,
    ⟨areaIndex (1,5,8),true,(40601/125000)⟩,
    ⟨areaIndex (0,6,8),true,(4446/15625)⟩,
    ⟨areaIndex (0,3,8),true,(6017/20000)⟩,
    ⟨areaIndex (0,1,8),true,(318517/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[87,
    26,
    0,
    37,
    77],⟨areaIndex (2,3,5),true,(127737/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    25,
    65,
    40,
    79],⟨areaIndex (2,7,8),true,(65897/500000)⟩⟩,
    .regular ⟨.polynomial 10,[84,
    26,
    8,
    0,
    65],⟨areaIndex (2,3,8),true,(119347/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[87,
    76,
    85,
    78,
    88],⟨areaIndex (0,5,8),true,(126219/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[5,
    9,
    86,
    71,
    67],⟨areaIndex (0,2,6),true,(106671/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[78,
    29,
    69,
    34,
    82],⟨areaIndex (4,7,8),true,(72449/250000)⟩⟩,
    .regular ⟨.polynomial 14,[85,
    2,
    12,
    76,
    69],⟨areaIndex (0,3,5),true,(30753/200000)⟩⟩,
    .regular ⟨.polynomial 15,[0,
    31,
    86,
    33,
    84],⟨areaIndex (3,5,7),true,(143353/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7),true,(143353/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(30753/200000)⟩,
    ⟨areaIndex (4,7,8),true,(72449/250000)⟩,
    ⟨areaIndex (0,2,6),true,(106671/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(126219/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(119347/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(65897/500000)⟩,
    ⟨areaIndex (2,3,5),true,(127737/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 16,[4,
    32,
    72,
    34,
    85],⟨areaIndex (5,7,8),true,(58299/200000)⟩⟩,
    .regular ⟨.polynomial 17,[5,
    3,
    73,
    29,
    20],⟨areaIndex (0,4,8),true,(7239/62500)⟩⟩,
    .support 18 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [12,
    35] ⟨areaIndex (3,5,6),true,(62161/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,1,2,true⟩,[100,
    52,
    72,
    99,
    107,
    67],⟨areaIndex (1,2,9),false,(24141/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[95,
    46,
    83,
    7,
    94,
    15],⟨areaIndex (2,6,8),true,(131171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[96,
    47,
    84,
    8,
    92,
    52,
    5],⟨areaIndex (3,6,7),true,(128157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[97,
    48,
    85,
    9,
    78,
    12,
    5],⟨areaIndex (6,7,8),true,(226967/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),9,1,3,true⟩,[92,
    38,
    76,
    91,
    109,
    66],⟨areaIndex (1,3,9),false,(595933/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,9),false,(595933/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(226967/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(128157/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(131171/1000000)⟩,
    ⟨areaIndex (1,2,9),false,(24141/40000)⟩,
    ⟨areaIndex (3,5,6),true,(62161/500000)⟩,
    ⟨areaIndex (0,4,8),true,(7239/62500)⟩,
    ⟨areaIndex (5,7,8),true,(58299/200000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[82,
    24,
    77,
    81,
    96,
    93],⟨areaIndex (0,3,9),false,(237627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[83,
    25,
    78,
    82,
    99,
    4],⟨areaIndex (2,8,9),true,(25071/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[84,
    26,
    79,
    83,
    11,
    7,
    43],⟨areaIndex (3,5,9),false,(363731/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[85,
    27,
    80,
    84,
    98,
    5,
    43],⟨areaIndex (3,7,9),true,(26277/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[86,
    28,
    81,
    85,
    84,
    5],⟨areaIndex (7,8,9),true,(139929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[84,
    6,
    26,
    88,
    84],⟨areaIndex (0,6,8),false,(552153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[85,
    7,
    27,
    89,
    103,
    20],⟨areaIndex (2,6,8),false,(12211/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[86,
    2,
    84,
    85,
    86],⟨areaIndex (0,7,9),false,(639191/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,7,9),false,(639191/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(12211/25000)⟩,
    ⟨areaIndex (0,6,8),false,(552153/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(139929/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(26277/200000)⟩,
    ⟨areaIndex (3,5,9),false,(363731/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(25071/200000)⟩,
    ⟨areaIndex (0,3,9),false,(237627/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    33,
    89,
    91,
    121,
    81,
    79],⟨areaIndex (1,2,6),true,(61903/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[85,
    60,
    73,
    0,
    77,
    22,
    54],⟨areaIndex (3,6,8),true,(1093/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[82,
    13,
    69,
    1,
    85,
    30],⟨areaIndex (1,5,6),true,(94253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[15,
    59,
    69,
    2,
    120,
    113,
    99],⟨areaIndex (0,4,6),true,(126451/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[16,
    60,
    70,
    3,
    120,
    112,
    96],⟨areaIndex (0,5,6),true,(66377/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[80,
    3,
    72,
    82,
    86,
    68,
    27],⟨areaIndex (2,6,7),true,(24549/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[77,
    48,
    74,
    78,
    80,
    57,
    10],⟨areaIndex (3,6,9),true,(31847/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[59,
    45,
    54,
    58,
    126,
    124,
    38],⟨areaIndex (0,1,9),true,(33281/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,9),true,(33281/200000)⟩,
    ⟨areaIndex (3,6,9),true,(31847/250000)⟩,
    ⟨areaIndex (2,6,7),true,(24549/250000)⟩,
    ⟨areaIndex (0,5,6),true,(66377/500000)⟩,
    ⟨areaIndex (0,4,6),true,(126451/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(94253/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(1093/6250)⟩,
    ⟨areaIndex (1,2,6),true,(61903/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[60,
    46,
    55,
    59,
    112,
    4,
    37],⟨areaIndex (0,6,9),true,(66567/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[61,
    47,
    56,
    60,
    112,
    107,
    97],⟨areaIndex (0,7,9),true,(384093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[62,
    48,
    57,
    61,
    88,
    83,
    38],⟨areaIndex (1,5,9),true,(167527/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[63,
    49,
    58,
    62,
    34,
    71,
    38],⟨areaIndex (2,5,9),true,(43/320)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[64,
    50,
    59,
    63,
    76,
    71,
    23],⟨areaIndex (2,6,9),true,(99817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[65,
    51,
    60,
    64,
    26,
    59,
    39],⟨areaIndex (5,6,9),true,(33407/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[66,
    52,
    61,
    65,
    30,
    59,
    29],⟨areaIndex (5,7,9),true,(137389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[55,
    18,
    53,
    54,
    114,
    109,
    35],⟨areaIndex (0,5,9),true,(123537/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,9),true,(123537/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(137389/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(33407/250000)⟩,
    ⟨areaIndex (2,6,9),true,(99817/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(43/320)⟩,
    ⟨areaIndex (1,5,9),true,(167527/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(384093/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(66567/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 19,[101,
    8,
    81],⟨areaIndex (0,1,8),true,(70481/200000)⟩⟩,
    .regular ⟨.polynomial 20,[121,
    36,
    81],⟨areaIndex (0,2,3),true,(292719/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[14,
    37,
    77],⟨areaIndex (0,2,4),true,(163061/500000)⟩⟩,
    .regular ⟨.polynomial 22,[14,
    38,
    77],⟨areaIndex (0,2,5),true,(13297/40000)⟩⟩,
    .regular ⟨.polynomial 23,[124,
    111,
    30],⟨areaIndex (0,3,7),true,(314157/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[17,
    112,
    63],⟨areaIndex (0,4,7),true,(172141/500000)⟩⟩,
    .regular ⟨.polynomial 25,[17,
    113,
    59],⟨areaIndex (0,5,7),true,(159377/500000)⟩⟩,
    .regular ⟨.polynomial 26,[108,
    14,
    55],⟨areaIndex (0,6,8),true,(159567/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,6,8),true,(159567/500000)⟩,
    ⟨areaIndex (0,5,7),true,(159377/500000)⟩,
    ⟨areaIndex (0,4,7),true,(172141/500000)⟩,
    ⟨areaIndex (0,3,7),true,(314157/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(13297/40000)⟩,
    ⟨areaIndex (0,2,4),true,(163061/500000)⟩,
    ⟨areaIndex (0,2,3),true,(292719/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(70481/200000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 27,[21,
    23,
    82],⟨areaIndex (1,2,5),true,(311059/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[24,
    91,
    12],⟨areaIndex (1,2,9),true,(316623/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[23,
    103,
    39],⟨areaIndex (1,3,5),true,(12463/40000)⟩⟩,
    .regular ⟨.polynomial 30,[104,
    94,
    25],⟨areaIndex (1,3,8),true,(4511/12500)⟩⟩,
    .regular ⟨.polynomial 31,[105,
    94,
    21],⟨areaIndex (1,3,9),true,(78347/250000)⟩⟩,
    .regular ⟨.polynomial 32,[94,
    18,
    63],⟨areaIndex (1,5,8),true,(353527/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[36,
    18,
    64],⟨areaIndex (2,5,8),true,(35273/100000)⟩⟩,
    .regular ⟨.polynomial 34,[69,
    70,
    34],⟨areaIndex (4,7,8),true,(325929/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,7,8),true,(325929/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(35273/100000)⟩,
    ⟨areaIndex (1,5,8),true,(353527/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(78347/250000)⟩,
    ⟨areaIndex (1,3,8),true,(4511/12500)⟩,
    ⟨areaIndex (1,3,5),true,(12463/40000)⟩,
    ⟨areaIndex (1,2,9),true,(316623/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(311059/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 35,[66,
    18,
    64],⟨areaIndex (5,6,8),true,(79907/250000)⟩⟩,
    .regular ⟨.polynomial 36,[67,
    18,
    36],⟨areaIndex (5,7,8),true,(185159/500000)⟩⟩,
    .regular ⟨.polynomial 37,[121,
    125,
    10],⟨areaIndex (6,7,8),false,(229993/500000)⟩⟩,
    .regular ⟨.polynomial 6,[156,
    57,
    141,
    116,
    115],⟨areaIndex (0,2,7),true,(6591/62500)⟩⟩,
    .regular ⟨.polynomial 38,[150,
    121,
    19,
    26,
    123],⟨areaIndex (0,1,9),true,(84337/500000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    6,
    17,
    58,
    142],⟨areaIndex (2,3,5),true,(76257/500000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    86,
    126,
    101,
    140],⟨areaIndex (2,7,8),true,(66309/500000)⟩⟩,
    .regular ⟨.polynomial 10,[145,
    87,
    69,
    0,
    126],⟨areaIndex (2,3,8),true,(119631/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,8),true,(119631/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(66309/500000)⟩,
    ⟨areaIndex (2,3,5),true,(76257/500000)⟩,
    ⟨areaIndex (0,1,9),true,(84337/500000)⟩,
    ⟨areaIndex (0,2,7),true,(6591/62500)⟩,
    ⟨areaIndex (6,7,8),false,(229993/500000)⟩,
    ⟨areaIndex (5,7,8),true,(185159/500000)⟩,
    ⟨areaIndex (5,6,8),true,(79907/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 11,[20,
    54,
    146,
    139,
    149],⟨areaIndex (0,5,8),true,(129647/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[5,
    17,
    147,
    132,
    128],⟨areaIndex (0,2,6),true,(14059/125000)⟩⟩,
    .regular ⟨.polynomial 40,[138,
    46,
    32,
    93,
    49],⟨areaIndex (4,7,9),true,(100871/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    2,
    73,
    20,
    130],⟨areaIndex (0,3,5),true,(7833/50000)⟩⟩,
    .regular ⟨.polynomial 41,[23,
    10,
    21,
    92,
    131],⟨areaIndex (3,5,7),true,(167387/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[136,
    86,
    21,
    87,
    10],⟨areaIndex (0,4,6),true,(28713/200000)⟩⟩,
    .regular ⟨.polynomial 43,[17,
    89,
    35,
    97,
    51],⟨areaIndex (1,4,9),true,(61481/500000)⟩⟩,
    .regular ⟨.polynomial 44,[41,
    15,
    8,
    89,
    12],⟨areaIndex (2,4,7),true,(105567/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,7),true,(105567/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(61481/500000)⟩,
    ⟨areaIndex (0,4,6),true,(28713/200000)⟩,
    ⟨areaIndex (3,5,7),true,(167387/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(7833/50000)⟩,
    ⟨areaIndex (4,7,9),true,(100871/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(14059/125000)⟩,
    ⟨areaIndex (0,5,8),true,(129647/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 45,[106,
    57,
    42,
    15,
    49],⟨areaIndex (5,6,7),true,(107473/1000000)⟩⟩,
    .support 46 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [20,
    167] ⟨areaIndex (0,3,9),true,(28979/250000)⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [91,
    52] ⟨areaIndex (0,4,8),true,(129667/1000000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    113] ⟨areaIndex (2,3,6),true,(96037/1000000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [26,
    60] ⟨areaIndex (1,2,3),true,(132179/1000000)⟩,
    .support 18 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    102] ⟨areaIndex (3,5,6),true,(137287/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[172,
    131,
    158,
    169,
    150,
    7,
    105],⟨areaIndex (4,6,9),true,(48661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[168,
    120,
    140,
    18,
    37,
    2,
    15],⟨areaIndex (2,3,9),true,(142539/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,9),true,(142539/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(48661/500000)⟩,
    ⟨areaIndex (3,5,6),true,(137287/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(132179/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(96037/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(129667/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(28979/250000)⟩,
    ⟨areaIndex (5,6,7),true,(107473/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),9,2,7,false⟩,[169,
    121,
    141,
    19,
    20,
    137,
    17],⟨areaIndex (2,7,9),true,(25851/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[164,
    115,
    52,
    15,
    163,
    26],⟨areaIndex (2,6,8),true,(71577/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[165,
    116,
    53,
    16,
    37,
    121,
    13],⟨areaIndex (3,6,7),true,(66393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[166,
    117,
    54,
    17,
    37,
    11,
    104],⟨areaIndex (4,6,7),true,(31857/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[167,
    118,
    55,
    18,
    148,
    21,
    26],⟨areaIndex (6,7,8),true,(120511/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[168,
    119,
    56,
    19,
    51,
    4,
    46],⟨areaIndex (6,7,9),true,(72277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[64,
    94,
    147,
    53,
    166,
    163],⟨areaIndex (0,3,9),false,(1127/2500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,7,false⟩,[65,
    95,
    148,
    54,
    27,
    57,
    24],⟨areaIndex (2,7,9),true,(53859/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,7,9),true,(53859/500000)⟩,
    ⟨areaIndex (0,3,9),false,(1127/2500)⟩,
    ⟨areaIndex (6,7,9),true,(72277/500000)⟩,
    ⟨areaIndex (6,7,8),true,(120511/500000)⟩,
    ⟨areaIndex (4,6,7),true,(31857/250000)⟩,
    ⟨areaIndex (3,6,7),true,(66393/500000)⟩,
    ⟨areaIndex (2,6,8),true,(71577/500000)⟩,
    ⟨areaIndex (2,7,9),true,(25851/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[66,
    96,
    149,
    55,
    170,
    6],⟨areaIndex (2,8,9),true,(140809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[67,
    97,
    150,
    56,
    21,
    11,
    114],⟨areaIndex (3,5,9),false,(67499/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[68,
    98,
    151,
    57,
    45,
    7,
    114],⟨areaIndex (3,7,9),true,(136951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    99,
    152,
    58,
    155,
    6],⟨areaIndex (7,8,9),true,(157293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[155,
    7,
    44,
    159,
    155],⟨areaIndex (0,6,8),false,(269049/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[156,
    8,
    45,
    160,
    174,
    30],⟨areaIndex (2,6,8),false,(445743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,4,true⟩,[157,
    2,
    155,
    60,
    48,
    19],⟨areaIndex (0,4,9),true,(4691/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[158,
    3,
    156,
    61,
    158],⟨areaIndex (0,7,9),false,(621827/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,7,9),false,(621827/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(4691/50000)⟩,
    ⟨areaIndex (2,6,8),false,(445743/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(269049/500000)⟩,
    ⟨areaIndex (7,8,9),true,(157293/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(136951/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(67499/200000)⟩,
    ⟨areaIndex (2,8,9),true,(140809/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    10,
    63,
    163,
    193,
    153,
    46],⟨areaIndex (1,2,6),true,(31611/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[157,
    132,
    145,
    0,
    45,
    33,
    126],⟨areaIndex (3,6,8),true,(178191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[154,
    16,
    141,
    1,
    49,
    44],⟨areaIndex (1,5,6),true,(20249/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[87,
    62,
    141,
    2,
    191,
    55,
    59],⟨areaIndex (0,5,6),true,(136291/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[151,
    2,
    143,
    153,
    157,
    139,
    37],⟨areaIndex (2,6,7),true,(49153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[148,
    17,
    145,
    149,
    48,
    128,
    10],⟨areaIndex (3,6,9),true,(129011/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[130,
    116,
    125,
    129,
    60,
    59,
    184],⟨areaIndex (0,2,9),true,(370051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[131,
    117,
    126,
    130,
    183,
    33,
    55],⟨areaIndex (0,6,9),true,(142357/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,6,9),true,(142357/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(370051/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(129011/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(49153/500000)⟩,
    ⟨areaIndex (0,5,6),true,(136291/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(20249/200000)⟩,
    ⟨areaIndex (3,6,8),true,(178191/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(31611/250000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[132,
    118,
    127,
    131,
    59,
    58,
    168],⟨areaIndex (0,7,9),true,(387081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[133,
    119,
    128,
    132,
    54,
    154,
    51],⟨areaIndex (1,5,9),true,(178461/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[134,
    120,
    129,
    133,
    44,
    142,
    51],⟨areaIndex (2,5,9),true,(74973/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[135,
    121,
    130,
    134,
    29,
    129,
    50],⟨areaIndex (5,6,9),true,(5653/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[136,
    122,
    131,
    135,
    39,
    129,
    50],⟨areaIndex (5,7,9),true,(19467/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,7,8),9,2,6,true⟩,[120,
    17,
    119,
    0,
    143,
    8,
    27],⟨areaIndex (2,6,9),true,(102521/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[190,
    44,
    34],⟨areaIndex (0,2,3),true,(301509/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[11,
    45,
    145],⟨areaIndex (0,2,5),true,(341763/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,5),true,(341763/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(301509/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(102521/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(19467/125000)⟩,
    ⟨areaIndex (5,6,9),true,(5653/40000)⟩,
    ⟨areaIndex (2,5,9),true,(74973/500000)⟩,
    ⟨areaIndex (1,5,9),true,(178461/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(387081/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 23,[192,
    179,
    29],⟨areaIndex (0,3,7),true,(159393/500000)⟩⟩,
    .regular ⟨.polynomial 50,[174,
    39,
    136],⟨areaIndex (0,3,8),true,(75479/250000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    181,
    30],⟨areaIndex (0,4,7),true,(363993/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[15,
    182,
    42],⟨areaIndex (0,5,7),true,(84191/250000)⟩⟩,
    .regular ⟨.polynomial 26,[177,
    12,
    124],⟨areaIndex (0,6,8),true,(328357/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[20,
    159,
    7],⟨areaIndex (1,2,9),true,(64393/200000)⟩⟩,
    .regular ⟨.polynomial 29,[19,
    171,
    40],⟨areaIndex (1,3,5),true,(82883/250000)⟩⟩,
    .regular ⟨.polynomial 30,[172,
    162,
    21],⟨areaIndex (1,3,8),true,(364191/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,3,8),true,(364191/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(82883/250000)⟩,
    ⟨areaIndex (1,2,9),true,(64393/200000)⟩,
    ⟨areaIndex (0,6,8),true,(328357/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(84191/250000)⟩,
    ⟨areaIndex (0,4,7),true,(363993/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(75479/250000)⟩,
    ⟨areaIndex (0,3,7),true,(159393/500000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 31,[173,
    162,
    18],⟨areaIndex (1,3,9),true,(315011/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[162,
    15,
    131],⟨areaIndex (1,5,8),true,(364461/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[33,
    15,
    132],⟨areaIndex (2,5,8),true,(76751/200000)⟩⟩,
    .regular ⟨.polynomial 51,[137,
    44,
    131],⟨areaIndex (4,6,8),true,(141661/500000)⟩⟩,
    .regular ⟨.polynomial 34,[138,
    57,
    32],⟨areaIndex (4,7,8),true,(87791/250000)⟩⟩,
    .regular ⟨.polynomial 35,[135,
    17,
    133],⟨areaIndex (5,6,8),true,(13093/40000)⟩⟩,
    .regular ⟨.polynomial 36,[136,
    17,
    34],⟨areaIndex (5,7,8),true,(406029/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[190,
    194,
    10],⟨areaIndex (6,7,8),false,(450763/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (6,7,8),false,(450763/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(406029/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(13093/40000)⟩,
    ⟨areaIndex (4,7,8),true,(87791/250000)⟩,
    ⟨areaIndex (4,6,8),true,(141661/500000)⟩,
    ⟨areaIndex (2,5,8),true,(76751/200000)⟩,
    ⟨areaIndex (1,5,8),true,(364461/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(315011/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 6,[225,
    65,
    210,
    185,
    184],⟨areaIndex (0,2,7),true,(105561/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[26,
    156,
    34,
    49,
    42],⟨areaIndex (2,4,9),true,(53003/500000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    7,
    18,
    66,
    211],⟨areaIndex (2,3,5),true,(167097/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    155,
    195,
    170,
    209],⟨areaIndex (2,7,8),true,(33159/250000)⟩⟩,
    .regular ⟨.polynomial 10,[214,
    156,
    18,
    0,
    195],⟨areaIndex (2,3,8),true,(599/5000)⟩⟩,
    .regular ⟨.polynomial 11,[21,
    58,
    215,
    208,
    218],⟨areaIndex (0,5,8),true,(17121/125000)⟩⟩,
    .regular ⟨.polynomial 53,[68,
    8,
    17,
    168,
    40],⟨areaIndex (0,5,6),true,(1511/10000)⟩⟩,
    .regular ⟨.polynomial 12,[6,
    18,
    217,
    202,
    198],⟨areaIndex (0,2,6),true,(113627/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,6),true,(113627/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(1511/10000)⟩,
    ⟨areaIndex (0,5,8),true,(17121/125000)⟩,
    ⟨areaIndex (2,3,8),true,(599/5000)⟩,
    ⟨areaIndex (2,7,8),true,(33159/250000)⟩,
    ⟨areaIndex (2,3,5),true,(167097/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(53003/500000)⟩,
    ⟨areaIndex (0,2,7),true,(105561/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 40,[41,
    45,
    31,
    163,
    49],⟨areaIndex (4,7,9),true,(27089/250000)⟩⟩,
    .regular ⟨.polynomial 14,[24,
    3,
    23,
    21,
    200],⟨areaIndex (0,3,5),true,(20831/125000)⟩⟩,
    .regular ⟨.polynomial 41,[25,
    11,
    22,
    162,
    201],⟨areaIndex (3,5,7),true,(184327/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[42,
    15,
    182,
    174,
    45],⟨areaIndex (1,4,6),true,(99773/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[43,
    14,
    183,
    174,
    46],⟨areaIndex (1,5,6),true,(22451/200000)⟩⟩,
    .regular ⟨.polynomial 43,[20,
    160,
    35,
    168,
    51],⟨areaIndex (1,4,9),true,(6799/50000)⟩⟩,
    .regular ⟨.polynomial 44,[41,
    17,
    10,
    58,
    14],⟨areaIndex (2,4,7),true,(713/6250)⟩⟩,
    .regular ⟨.polynomial 45,[177,
    58,
    42,
    17,
    49],⟨areaIndex (5,6,7),true,(30619/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,6,7),true,(30619/250000)⟩,
    ⟨areaIndex (2,4,7),true,(713/6250)⟩,
    ⟨areaIndex (1,4,9),true,(6799/50000)⟩,
    ⟨areaIndex (1,5,6),true,(22451/200000)⟩,
    ⟨areaIndex (1,4,6),true,(99773/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(184327/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(20831/125000)⟩,
    ⟨areaIndex (4,7,9),true,(27089/250000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 56,[61,
    18,
    46,
    0,
    16],⟨areaIndex (3,5,6),true,(144839/1000000)⟩⟩,
    .support 46 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [24,
    239] ⟨areaIndex (0,3,9),true,(116517/1000000)⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    53] ⟨areaIndex (0,4,8),true,(67147/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [64,
    185] ⟨areaIndex (2,3,6),true,(19901/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[231,
    182,
    13,
    12,
    230,
    25],⟨areaIndex (2,6,8),true,(148561/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[232,
    183,
    14,
    13,
    36,
    188,
    10],⟨areaIndex (3,6,7),true,(136143/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[233,
    184,
    15,
    14,
    35,
    7,
    171],⟨areaIndex (4,6,7),true,(66017/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[234,
    185,
    16,
    15,
    215,
    19,
    24],⟨areaIndex (6,7,8),true,(15437/62500)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (6,7,8),true,(15437/62500)⟩,
    ⟨areaIndex (4,6,7),true,(66017/500000)⟩,
    ⟨areaIndex (3,6,7),true,(136143/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(148561/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(19901/200000)⟩,
    ⟨areaIndex (0,4,8),true,(67147/500000)⟩,
    ⟨areaIndex (0,3,9),true,(116517/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(144839/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[235,
    186,
    17,
    16,
    47,
    64,
    43],⟨areaIndex (6,7,9),true,(30189/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[60,
    161,
    214,
    49,
    233,
    230],⟨areaIndex (0,3,9),false,(444201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,7,false⟩,[61,
    162,
    215,
    50,
    25,
    53,
    22],⟨areaIndex (2,7,9),true,(54321/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[62,
    163,
    216,
    51,
    237,
    6],⟨areaIndex (2,8,9),true,(145421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[63,
    164,
    217,
    52,
    18,
    11,
    181],⟨areaIndex (3,5,9),false,(82009/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[64,
    165,
    218,
    53,
    44,
    7,
    181],⟨areaIndex (3,7,9),true,(139479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[65,
    166,
    219,
    54,
    43,
    7,
    174],⟨areaIndex (4,7,9),false,(5301/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[66,
    167,
    220,
    55,
    43,
    15,
    170],⟨areaIndex (5,7,9),false,(491291/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,7,9),false,(491291/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(5301/12500)⟩,
    ⟨areaIndex (3,7,9),true,(139479/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(82009/250000)⟩,
    ⟨areaIndex (2,8,9),true,(145421/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(54321/500000)⟩,
    ⟨areaIndex (0,3,9),false,(444201/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(30189/200000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[67,
    168,
    221,
    56,
    224,
    8],⟨areaIndex (7,8,9),true,(162433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[224,
    9,
    44,
    228,
    46,
    14],⟨areaIndex (0,4,6),true,(30273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[225,
    10,
    45,
    229,
    225],⟨areaIndex (0,6,8),false,(16629/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[226,
    11,
    46,
    230,
    244,
    31],⟨areaIndex (2,6,8),false,(434423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,4,true⟩,[227,
    3,
    225,
    59,
    49,
    17],⟨areaIndex (0,4,9),true,(98419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[228,
    4,
    226,
    60,
    228],⟨areaIndex (0,7,9),false,(616687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    13,
    62,
    233,
    263,
    223,
    48],⟨areaIndex (1,2,6),true,(127529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[227,
    202,
    27,
    0,
    47,
    34,
    196],⟨areaIndex (3,6,8),true,(17897/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,6,8),true,(17897/100000)⟩,
    ⟨areaIndex (1,2,6),true,(127529/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(616687/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(98419/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(434423/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(16629/31250)⟩,
    ⟨areaIndex (0,4,6),true,(30273/200000)⟩,
    ⟨areaIndex (7,8,9),true,(162433/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[226,
    202,
    27,
    1,
    26,
    38,
    187],⟨areaIndex (4,6,9),true,(100503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[220,
    1,
    212,
    222,
    226,
    208,
    37],⟨areaIndex (2,6,7),true,(98309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[217,
    19,
    214,
    30,
    49,
    197,
    12],⟨areaIndex (3,6,9),true,(65501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[199,
    185,
    194,
    198,
    251,
    9,
    54],⟨areaIndex (0,6,9),true,(145393/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[200,
    186,
    195,
    199,
    59,
    57,
    236],⟨areaIndex (0,7,9),true,(196787/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[201,
    187,
    196,
    200,
    54,
    222,
    51],⟨areaIndex (1,5,9),true,(183971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[202,
    188,
    197,
    201,
    43,
    210,
    51],⟨areaIndex (2,5,9),true,(158081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[203,
    189,
    198,
    202,
    30,
    197,
    49],⟨areaIndex (5,6,9),true,(28809/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,6,9),true,(28809/200000)⟩,
    ⟨areaIndex (2,5,9),true,(158081/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(183971/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(196787/500000)⟩,
    ⟨areaIndex (0,6,9),true,(145393/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(65501/500000)⟩,
    ⟨areaIndex (2,6,7),true,(98309/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(100503/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[204,
    190,
    199,
    203,
    37,
    197,
    49],⟨areaIndex (5,7,9),true,(20641/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[193,
    16,
    191,
    40,
    252,
    61,
    43],⟨areaIndex (0,5,9),true,(128211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,7,8),9,2,6,true⟩,[189,
    17,
    188,
    1,
    212,
    8,
    29],⟨areaIndex (2,6,9),true,(52043/500000)⟩⟩,
    .regular ⟨.polynomial 20,[259,
    43,
    31],⟨areaIndex (0,2,3),true,(76533/250000)⟩⟩,
    .regular ⟨.polynomial 22,[45,
    44,
    214],⟨areaIndex (0,2,5),true,(357727/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[261,
    248,
    31],⟨areaIndex (0,3,7),true,(322143/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[243,
    36,
    205],⟨areaIndex (0,3,8),true,(302517/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[21,
    250,
    32],⟨areaIndex (0,4,7),true,(376399/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,7),true,(376399/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(302517/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(322143/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(357727/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(76533/250000)⟩,
    ⟨areaIndex (2,6,9),true,(52043/500000)⟩,
    ⟨areaIndex (0,5,9),true,(128211/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(20641/125000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 25,[49,
    251,
    40],⟨areaIndex (0,5,7),true,(22911/62500)⟩⟩,
    .regular ⟨.polynomial 26,[246,
    13,
    193],⟨areaIndex (0,6,8),true,(331393/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    228,
    7],⟨areaIndex (1,2,9),true,(64923/200000)⟩⟩,
    .regular ⟨.polynomial 29,[46,
    240,
    42],⟨areaIndex (1,3,5),true,(175047/500000)⟩⟩,
    .regular ⟨.polynomial 30,[241,
    231,
    20],⟨areaIndex (1,3,8),true,(36497/100000)⟩⟩,
    .regular ⟨.polynomial 31,[242,
    231,
    18],⟨areaIndex (1,3,9),true,(158501/500000)⟩⟩,
    .regular ⟨.polynomial 32,[231,
    16,
    200],⟨areaIndex (1,5,8),true,(369971/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[35,
    16,
    201],⟨areaIndex (2,5,8),true,(198251/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,8),true,(198251/500000)⟩,
    ⟨areaIndex (1,5,8),true,(369971/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(158501/500000)⟩,
    ⟨areaIndex (1,3,8),true,(36497/100000)⟩,
    ⟨areaIndex (1,3,5),true,(175047/500000)⟩,
    ⟨areaIndex (1,2,9),true,(64923/200000)⟩,
    ⟨areaIndex (0,6,8),true,(331393/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(22911/62500)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 51,[206,
    23,
    200],⟨areaIndex (4,6,8),true,(286503/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[207,
    56,
    32],⟨areaIndex (4,7,8),true,(363789/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[204,
    18,
    202],⟨areaIndex (5,6,8),true,(66009/200000)⟩⟩,
    .regular ⟨.polynomial 36,[205,
    18,
    34],⟨areaIndex (5,7,8),true,(420561/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[259,
    263,
    10],⟨areaIndex (6,7,8),false,(447727/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[294,
    65,
    279,
    254,
    253],⟨areaIndex (0,2,7),true,(105563/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[18,
    6,
    17,
    65,
    279],⟨areaIndex (2,3,5),true,(175257/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[281,
    223,
    16,
    67,
    262],⟨areaIndex (2,3,8),true,(119891/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,8),true,(119891/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(175257/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(105563/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(447727/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(420561/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(66009/200000)⟩,
    ⟨areaIndex (4,7,8),true,(363789/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(286503/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 11,[19,
    53,
    282,
    275,
    285],⟨areaIndex (0,5,8),true,(141659/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[3,
    15,
    283,
    268,
    264],⟨areaIndex (0,2,6),true,(22799/200000)⟩⟩,
    .regular ⟨.polynomial 40,[37,
    44,
    29,
    229,
    43],⟨areaIndex (0,3,9),true,(118679/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[38,
    45,
    30,
    230,
    49],⟨areaIndex (4,7,9),true,(14163/125000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    3,
    21,
    19,
    267],⟨areaIndex (0,3,5),true,(89741/500000)⟩⟩,
    .regular ⟨.polynomial 41,[23,
    9,
    20,
    229,
    268],⟨areaIndex (3,5,7),true,(48609/250000)⟩⟩,
    .regular ⟨.polynomial 57,[28,
    2,
    33,
    225,
    46],⟨areaIndex (0,4,9),true,(104071/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[274,
    12,
    21,
    63,
    10],⟨areaIndex (0,5,6),true,(19901/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,6),true,(19901/125000)⟩,
    ⟨areaIndex (0,4,9),true,(104071/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(48609/250000)⟩,
    ⟨areaIndex (0,3,5),true,(89741/500000)⟩,
    ⟨areaIndex (4,7,9),true,(14163/125000)⟩,
    ⟨areaIndex (0,3,9),true,(118679/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(22799/200000)⟩,
    ⟨areaIndex (0,5,8),true,(141659/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 54,[41,
    15,
    251,
    243,
    44],⟨areaIndex (1,4,6),true,(52007/500000)⟩⟩,
    .regular ⟨.polynomial 55,[42,
    14,
    252,
    243,
    45],⟨areaIndex (1,5,6),true,(116797/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[20,
    229,
    36,
    237,
    53],⟨areaIndex (1,4,9),true,(35507/250000)⟩⟩,
    .regular ⟨.polynomial 44,[41,
    17,
    79,
    60,
    14],⟨areaIndex (2,4,7),true,(7437/62500)⟩⟩,
    .regular ⟨.polynomial 45,[246,
    60,
    42,
    17,
    48],⟨areaIndex (5,6,7),true,(127563/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[63,
    18,
    45,
    0,
    16],⟨areaIndex (3,5,6),true,(151349/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    51] ⟨areaIndex (0,4,8),true,(68737/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [65,
    253] ⟨areaIndex (2,3,6),true,(102021/1000000)⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6),true,(102021/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68737/500000)⟩,
    ⟨areaIndex (3,5,6),true,(151349/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(127563/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(7437/62500)⟩,
    ⟨areaIndex (1,4,9),true,(35507/250000)⟩,
    ⟨areaIndex (1,5,6),true,(116797/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(52007/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[299,
    250,
    8,
    14,
    298,
    24],⟨areaIndex (2,6,8),true,(75377/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[300,
    251,
    9,
    15,
    35,
    256,
    11],⟨areaIndex (3,6,7),true,(138203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[301,
    252,
    10,
    16,
    34,
    6,
    239],⟨areaIndex (4,6,7),true,(134931/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[302,
    253,
    11,
    17,
    283,
    87,
    23],⟨areaIndex (6,7,8),true,(249409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[303,
    254,
    12,
    18,
    47,
    65,
    43],⟨areaIndex (6,7,9),true,(153933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[58,
    229,
    282,
    49,
    301,
    298],⟨areaIndex (0,3,9),false,(441293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[59,
    230,
    283,
    50,
    304,
    5],⟨areaIndex (2,8,9),true,(36859/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    231,
    284,
    51,
    18,
    9,
    248],⟨areaIndex (3,5,9),false,(80447/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,9),false,(80447/250000)⟩,
    ⟨areaIndex (2,8,9),true,(36859/250000)⟩,
    ⟨areaIndex (0,3,9),false,(441293/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(153933/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(249409/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(134931/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(138203/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(75377/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    232,
    285,
    52,
    42,
    6,
    248],⟨areaIndex (3,7,9),true,(140947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[62,
    233,
    286,
    53,
    41,
    6,
    241],⟨areaIndex (4,7,9),false,(208711/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[63,
    234,
    287,
    54,
    41,
    13,
    237],⟨areaIndex (5,7,9),false,(480919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[64,
    235,
    288,
    55,
    291,
    7],⟨areaIndex (7,8,9),true,(82339/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[291,
    8,
    42,
    295,
    44,
    13],⟨areaIndex (0,4,6),true,(31537/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[292,
    9,
    43,
    296,
    292],⟨areaIndex (0,6,8),false,(529711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[293,
    10,
    44,
    297,
    311,
    98],⟨areaIndex (2,6,8),false,(430699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[294,
    3,
    292,
    58,
    294],⟨areaIndex (0,7,9),false,(307221/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,7,9),false,(307221/500000)⟩,
    ⟨areaIndex (2,6,8),false,(430699/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(529711/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(31537/200000)⟩,
    ⟨areaIndex (7,8,9),true,(82339/500000)⟩,
    ⟨areaIndex (5,7,9),false,(480919/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(208711/500000)⟩,
    ⟨areaIndex (3,7,9),true,(140947/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    11,
    60,
    299,
    329,
    289,
    45],⟨areaIndex (1,2,6),true,(16007/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[293,
    268,
    24,
    0,
    44,
    33,
    262],⟨areaIndex (3,6,8),true,(11203/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[281,
    15,
    278,
    25,
    44,
    261,
    9],⟨areaIndex (3,6,9),true,(26483/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,5),6,4,9,true⟩,[281,
    22,
    279,
    25,
    24,
    254,
    31],⟨areaIndex (4,6,9),true,(51119/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[264,
    250,
    259,
    263,
    316,
    7,
    50],⟨areaIndex (0,6,9),true,(73531/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[265,
    251,
    260,
    264,
    55,
    53,
    301],⟨areaIndex (0,7,9),true,(397947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[266,
    252,
    261,
    265,
    50,
    287,
    47],⟨areaIndex (1,5,9),true,(37653/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[267,
    253,
    262,
    266,
    40,
    275,
    47],⟨areaIndex (2,5,9),true,(16181/100000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,9),true,(16181/100000)⟩,
    ⟨areaIndex (1,5,9),true,(37653/200000)⟩,
    ⟨areaIndex (0,7,9),true,(397947/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(73531/500000)⟩,
    ⟨areaIndex (4,6,9),true,(51119/500000)⟩,
    ⟨areaIndex (3,6,9),true,(26483/200000)⟩,
    ⟨areaIndex (3,6,8),true,(11203/62500)⟩,
    ⟨areaIndex (1,2,6),true,(16007/125000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[268,
    254,
    263,
    267,
    24,
    275,
    23],⟨areaIndex (2,6,9),true,(104911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[269,
    255,
    264,
    268,
    27,
    263,
    46],⟨areaIndex (5,6,9),true,(145691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[270,
    256,
    265,
    269,
    36,
    263,
    46],⟨areaIndex (5,7,9),true,(169523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[271,
    257,
    266,
    270,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(31187/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[260,
    16,
    258,
    40,
    319,
    59,
    43],⟨areaIndex (0,5,9),true,(132731/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[325,
    43,
    29],⟨areaIndex (0,2,3),true,(38627/125000)⟩⟩,
    .regular ⟨.polynomial 22,[38,
    44,
    280],⟨areaIndex (0,2,5),true,(366203/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[327,
    314,
    29],⟨areaIndex (0,3,7),true,(324203/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,3,7),true,(324203/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(366203/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(38627/125000)⟩,
    ⟨areaIndex (0,5,9),true,(132731/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(31187/200000)⟩,
    ⟨areaIndex (5,7,9),true,(169523/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(145691/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(104911/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 50,[309,
    45,
    271],⟨areaIndex (0,3,8),true,(304679/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    316,
    30],⟨areaIndex (0,4,7),true,(24101/62500)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    317,
    37],⟨areaIndex (0,5,7),true,(379771/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[312,
    14,
    259],⟨areaIndex (0,6,8),true,(166531/500000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    294,
    11],⟨areaIndex (1,2,9),true,(325967/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    306,
    39],⟨areaIndex (1,3,5),true,(180573/500000)⟩⟩,
    .regular ⟨.polynomial 30,[307,
    297,
    20],⟨areaIndex (1,3,8),true,(5707/15625)⟩⟩,
    .regular ⟨.polynomial 31,[308,
    297,
    20],⟨areaIndex (1,3,9),true,(63683/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,3,9),true,(63683/200000)⟩,
    ⟨areaIndex (1,3,8),true,(5707/15625)⟩,
    ⟨areaIndex (1,3,5),true,(180573/500000)⟩,
    ⟨areaIndex (1,2,9),true,(325967/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(166531/500000)⟩,
    ⟨areaIndex (0,5,7),true,(379771/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(24101/62500)⟩,
    ⟨areaIndex (0,3,8),true,(304679/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 32,[297,
    17,
    266],⟨areaIndex (1,5,8),true,(74853/200000)⟩⟩,
    .regular ⟨.polynomial 33,[34,
    17,
    267],⟨areaIndex (2,5,8),true,(201123/500000)⟩⟩,
    .regular ⟨.polynomial 51,[272,
    22,
    266],⟨areaIndex (4,6,8),true,(144119/500000)⟩⟩,
    .regular ⟨.polynomial 34,[273,
    55,
    31],⟨areaIndex (4,7,8),true,(185491/500000)⟩⟩,
    .regular ⟨.polynomial 35,[270,
    18,
    268],⟨areaIndex (5,6,8),true,(331691/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[271,
    18,
    33],⟨areaIndex (5,7,8),true,(427201/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[325,
    329,
    10],⟨areaIndex (6,7,8),false,(223029/500000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    5,
    16,
    63,
    344],⟨areaIndex (2,3,5),true,(17949/100000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,5),true,(17949/100000)⟩,
    ⟨areaIndex (6,7,8),false,(223029/500000)⟩,
    ⟨areaIndex (5,7,8),true,(427201/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(331691/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(185491/500000)⟩,
    ⟨areaIndex (4,6,8),true,(144119/500000)⟩,
    ⟨areaIndex (2,5,8),true,(201123/500000)⟩,
    ⟨areaIndex (1,5,8),true,(74853/200000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 10,[346,
    288,
    15,
    132,
    327],⟨areaIndex (2,3,8),true,(6011/50000)⟩⟩,
    .regular ⟨.polynomial 11,[18,
    50,
    347,
    340,
    350],⟨areaIndex (0,5,8),true,(1807/12500)⟩⟩,
    .regular ⟨.polynomial 12,[68,
    14,
    348,
    333,
    329],⟨areaIndex (0,2,6),true,(114197/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[60,
    42,
    29,
    294,
    41],⟨areaIndex (0,3,9),true,(123801/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[61,
    43,
    30,
    295,
    46],⟨areaIndex (4,7,9),true,(7319/62500)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    3,
    20,
    18,
    332],⟨areaIndex (0,3,5),true,(186413/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[22,
    8,
    19,
    294,
    333],⟨areaIndex (3,5,7),true,(39861/200000)⟩⟩,
    .regular ⟨.polynomial 57,[26,
    2,
    33,
    290,
    44],⟨areaIndex (0,4,9),true,(54637/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,4,9),true,(54637/500000)⟩,
    ⟨areaIndex (3,5,7),true,(39861/200000)⟩,
    ⟨areaIndex (0,3,5),true,(186413/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(7319/62500)⟩,
    ⟨areaIndex (0,3,9),true,(123801/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114197/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(1807/12500)⟩,
    ⟨areaIndex (2,3,8),true,(6011/50000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 58,[339,
    11,
    20,
    59,
    9],⟨areaIndex (0,5,6),true,(164403/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[40,
    14,
    316,
    308,
    42],⟨areaIndex (1,4,6),true,(5289/50000)⟩⟩,
    .regular ⟨.polynomial 55,[41,
    13,
    317,
    308,
    43],⟨areaIndex (1,5,6),true,(1187/10000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    294,
    36,
    302,
    51],⟨areaIndex (1,4,9),true,(29287/200000)⟩⟩,
    .regular ⟨.polynomial 44,[106,
    16,
    144,
    57,
    13],⟨areaIndex (2,4,7),true,(30471/250000)⟩⟩,
    .regular ⟨.polynomial 45,[311,
    57,
    107,
    16,
    46],⟨areaIndex (5,6,7),true,(32391/250000)⟩⟩,
    .regular ⟨.polynomial 56,[60,
    17,
    44,
    0,
    15],⟨areaIndex (3,5,6),true,(154833/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    49] ⟨areaIndex (0,4,8),true,(138987/1000000)⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,8),true,(138987/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(154833/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(32391/250000)⟩,
    ⟨areaIndex (2,4,7),true,(30471/250000)⟩,
    ⟨areaIndex (1,4,9),true,(29287/200000)⟩,
    ⟨areaIndex (1,5,6),true,(1187/10000)⟩,
    ⟨areaIndex (1,4,6),true,(5289/50000)⟩,
    ⟨areaIndex (0,5,6),true,(164403/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [62,
    318] ⟨areaIndex (2,3,6),true,(20713/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[364,
    315,
    8,
    14,
    363,
    23],⟨areaIndex (2,6,8),true,(75883/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[365,
    316,
    9,
    15,
    34,
    321,
    11],⟨areaIndex (3,6,7),true,(139259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[366,
    317,
    10,
    16,
    33,
    6,
    304],⟨areaIndex (4,6,7),true,(136949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[367,
    318,
    11,
    17,
    348,
    152,
    22],⟨areaIndex (6,7,8),true,(250531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    293,
    346,
    48,
    365,
    362],⟨areaIndex (0,3,9),false,(440097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    294,
    347,
    49,
    368,
    4],⟨areaIndex (2,8,9),true,(148287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    295,
    348,
    50,
    17,
    8,
    312],⟨areaIndex (3,5,9),false,(63753/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,5,9),false,(63753/200000)⟩,
    ⟨areaIndex (2,8,9),true,(148287/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(440097/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(250531/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(136949/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(139259/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(75883/500000)⟩,
    ⟨areaIndex (2,3,6),true,(20713/200000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    296,
    349,
    51,
    40,
    5,
    312],⟨areaIndex (3,7,9),true,(141713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[59,
    297,
    350,
    52,
    39,
    5,
    305],⟨areaIndex (4,7,9),false,(413799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    298,
    351,
    53,
    39,
    12,
    301],⟨areaIndex (5,7,9),false,(238233/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    299,
    352,
    54,
    355,
    6],⟨areaIndex (7,8,9),true,(82813/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[355,
    7,
    40,
    359,
    42,
    12],⟨areaIndex (0,4,6),true,(162087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[356,
    8,
    41,
    360,
    356],⟨areaIndex (0,6,8),false,(528589/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[357,
    9,
    42,
    361,
    375,
    162],⟨areaIndex (2,6,8),false,(107163/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[358,
    3,
    356,
    57,
    358],⟨areaIndex (0,7,9),false,(306747/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,7,9),false,(306747/500000)⟩,
    ⟨areaIndex (2,6,8),false,(107163/250000)⟩,
    ⟨areaIndex (0,6,8),false,(528589/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(162087/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(82813/500000)⟩,
    ⟨areaIndex (5,7,9),false,(238233/500000)⟩,
    ⟨areaIndex (4,7,9),false,(413799/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(141713/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    363,
    393,
    353,
    43],⟨areaIndex (1,2,6),true,(25663/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[357,
    332,
    23,
    0,
    42,
    32,
    326],⟨areaIndex (3,6,8),true,(179569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[345,
    14,
    342,
    24,
    42,
    325,
    9],⟨areaIndex (3,6,9),true,(133323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,5),6,4,9,true⟩,[345,
    21,
    343,
    24,
    23,
    318,
    30],⟨areaIndex (4,6,9),true,(2587/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[328,
    314,
    323,
    327,
    380,
    7,
    48],⟨areaIndex (0,6,9),true,(29629/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[329,
    315,
    324,
    328,
    53,
    51,
    365],⟨areaIndex (0,7,9),true,(100229/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[330,
    316,
    325,
    329,
    48,
    351,
    45],⟨areaIndex (1,5,9),true,(95501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[331,
    317,
    326,
    330,
    39,
    339,
    45],⟨areaIndex (2,5,9),true,(16359/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,9),true,(16359/100000)⟩,
    ⟨areaIndex (1,5,9),true,(95501/500000)⟩,
    ⟨areaIndex (0,7,9),true,(100229/250000)⟩,
    ⟨areaIndex (0,6,9),true,(29629/200000)⟩,
    ⟨areaIndex (4,6,9),true,(2587/25000)⟩,
    ⟨areaIndex (3,6,9),true,(133323/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(179569/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(25663/200000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[332,
    318,
    327,
    331,
    23,
    339,
    22],⟨areaIndex (2,6,9),true,(105367/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[333,
    319,
    328,
    332,
    26,
    327,
    44],⟨areaIndex (5,6,9),true,(73303/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[334,
    320,
    329,
    333,
    35,
    327,
    44],⟨areaIndex (5,7,9),true,(21447/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[335,
    321,
    330,
    334,
    24,
    23,
    22],⟨areaIndex (6,7,9),true,(157621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[324,
    16,
    322,
    39,
    383,
    57,
    42],⟨areaIndex (0,5,9),true,(6749/50000)⟩⟩,
    .regular ⟨.polynomial 20,[389,
    42,
    28],⟨areaIndex (0,2,3),true,(155381/500000)⟩⟩,
    .regular ⟨.polynomial 21,[17,
    43,
    345],⟨areaIndex (0,2,4),true,(92321/250000)⟩⟩,
    .regular ⟨.polynomial 22,[38,
    44,
    345],⟨areaIndex (0,2,5),true,(929/2500)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,5),true,(929/2500)⟩,
    ⟨areaIndex (0,2,4),true,(92321/250000)⟩,
    ⟨areaIndex (0,2,3),true,(155381/500000)⟩,
    ⟨areaIndex (0,5,9),true,(6749/50000)⟩,
    ⟨areaIndex (6,7,9),true,(157621/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(21447/125000)⟩,
    ⟨areaIndex (5,6,9),true,(73303/500000)⟩,
    ⟨areaIndex (2,6,9),true,(105367/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 23,[392,
    379,
    29],⟨areaIndex (0,3,7),true,(325259/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[374,
    45,
    336],⟨areaIndex (0,3,8),true,(309801/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[21,
    381,
    30],⟨areaIndex (0,4,7),true,(98009/250000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    382,
    37],⟨areaIndex (0,5,7),true,(386967/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[377,
    15,
    324],⟨areaIndex (0,6,8),true,(66829/200000)⟩⟩,
    .regular ⟨.polynomial 59,[380,
    378,
    15],⟨areaIndex (7,8,9),false,(94551/250000)⟩⟩,
    .regular ⟨.polynomial 28,[21,
    360,
    13],⟨areaIndex (1,2,9),true,(163341/500000)⟩⟩,
    .regular ⟨.polynomial 29,[44,
    372,
    40],⟨areaIndex (1,3,5),true,(366533/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,3,5),true,(366533/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(163341/500000)⟩,
    ⟨areaIndex (7,8,9),false,(94551/250000)⟩,
    ⟨areaIndex (0,6,8),true,(66829/200000)⟩,
    ⟨areaIndex (0,5,7),true,(386967/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(98009/250000)⟩,
    ⟨areaIndex (0,3,8),true,(309801/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(325259/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 30,[373,
    363,
    22],⟨areaIndex (1,3,8),true,(365569/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[374,
    363,
    22],⟨areaIndex (1,3,9),true,(319323/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[363,
    19,
    332],⟨areaIndex (1,5,8),true,(188501/500000)⟩⟩,
    .regular ⟨.polynomial 60,[367,
    365,
    15],⟨areaIndex (1,7,9),true,(343621/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[37,
    20,
    334],⟨areaIndex (2,5,8),true,(404877/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[339,
    25,
    333],⟨areaIndex (4,6,8),true,(7237/25000)⟩⟩,
    .regular ⟨.polynomial 34,[340,
    57,
    34],⟨areaIndex (4,7,8),true,(37573/100000)⟩⟩,
    .regular ⟨.polynomial 35,[337,
    21,
    335],⟨areaIndex (5,6,8),true,(166303/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,6,8),true,(166303/500000)⟩,
    ⟨areaIndex (4,7,8),true,(37573/100000)⟩,
    ⟨areaIndex (4,6,8),true,(7237/25000)⟩,
    ⟨areaIndex (2,5,8),true,(404877/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(343621/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(188501/500000)⟩,
    ⟨areaIndex (1,3,9),true,(319323/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(365569/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 36,[338,
    21,
    36],⟨areaIndex (5,7,8),true,(215101/500000)⟩⟩,
    .regular ⟨.polynomial 37,[392,
    396,
    12],⟨areaIndex (6,7,8),false,(17799/40000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    371,
    391,
    6,
    12],⟨areaIndex (0,1,9),true,(4577/25000)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    6,
    19,
    66,
    412],⟨areaIndex (2,3,5),true,(181933/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[414,
    356,
    18,
    200,
    395],⟨areaIndex (2,3,8),true,(120999/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[21,
    53,
    415,
    408,
    418],⟨areaIndex (0,5,8),true,(73101/500000)⟩⟩,
    .regular ⟨.polynomial 12,[136,
    17,
    416,
    401,
    397],⟨areaIndex (0,2,6),true,(14291/125000)⟩⟩,
    .regular ⟨.polynomial 40,[63,
    46,
    33,
    362,
    45],⟨areaIndex (0,3,9),true,(127527/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,3,9),true,(127527/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(14291/125000)⟩,
    ⟨areaIndex (0,5,8),true,(73101/500000)⟩,
    ⟨areaIndex (2,3,8),true,(120999/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(181933/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(4577/25000)⟩,
    ⟨areaIndex (6,7,8),false,(17799/40000)⟩,
    ⟨areaIndex (5,7,8),true,(215101/500000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 40,[64,
    47,
    34,
    363,
    50],⟨areaIndex (4,7,9),true,(119907/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[24,
    3,
    23,
    21,
    400],⟨areaIndex (0,3,5),true,(191987/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[25,
    9,
    22,
    362,
    401],⟨areaIndex (3,5,7),true,(201709/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[30,
    2,
    37,
    358,
    48],⟨areaIndex (0,4,9),true,(56111/500000)⟩⟩,
    .regular ⟨.polynomial 58,[407,
    12,
    23,
    62,
    10],⟨areaIndex (0,5,6),true,(20851/125000)⟩⟩,
    .regular ⟨.polynomial 54,[44,
    15,
    384,
    376,
    46],⟨areaIndex (1,4,6),true,(106831/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[45,
    14,
    385,
    376,
    47],⟨areaIndex (1,5,6),true,(119741/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[21,
    362,
    40,
    370,
    55],⟨areaIndex (1,4,9),true,(148887/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,4,9),true,(148887/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(119741/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(106831/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(20851/125000)⟩,
    ⟨areaIndex (0,4,9),true,(56111/500000)⟩,
    ⟨areaIndex (3,5,7),true,(201709/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(191987/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(119907/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 44,[174,
    17,
    212,
    60,
    14],⟨areaIndex (2,4,7),true,(123831/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[379,
    60,
    175,
    17,
    50],⟨areaIndex (5,6,7),true,(32659/250000)⟩⟩,
    .regular ⟨.polynomial 56,[63,
    18,
    48,
    0,
    16],⟨areaIndex (3,5,6),true,(15681/100000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    53] ⟨areaIndex (0,4,8),true,(2186/15625)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [65,
    386] ⟨areaIndex (2,3,6),true,(26089/250000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    333] ⟨areaIndex (1,2,3),true,(68189/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[439,
    391,
    411,
    19,
    40,
    0,
    17],⟨areaIndex (2,3,9),true,(73157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[434,
    385,
    10,
    16,
    433,
    26],⟨areaIndex (2,6,8),true,(38063/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,8),true,(38063/250000)⟩,
    ⟨areaIndex (2,3,9),true,(73157/500000)⟩,
    ⟨areaIndex (1,2,3),true,(68189/500000)⟩,
    ⟨areaIndex (2,3,6),true,(26089/250000)⟩,
    ⟨areaIndex (0,4,8),true,(2186/15625)⟩,
    ⟨areaIndex (3,5,6),true,(15681/100000)⟩,
    ⟨areaIndex (5,6,7),true,(32659/250000)⟩,
    ⟨areaIndex (2,4,7),true,(123831/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[435,
    386,
    11,
    17,
    39,
    391,
    13],⟨areaIndex (3,6,7),true,(139791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[436,
    387,
    12,
    18,
    38,
    8,
    374],⟨areaIndex (4,6,7),true,(17289/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[437,
    388,
    13,
    19,
    418,
    222,
    25],⟨areaIndex (6,7,8),true,(15691/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[61,
    363,
    416,
    54,
    435,
    432],⟨areaIndex (0,3,9),false,(219769/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[62,
    364,
    417,
    55,
    438,
    4],⟨areaIndex (2,8,9),true,(148687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[63,
    365,
    418,
    56,
    19,
    10,
    382],⟨areaIndex (3,5,9),false,(158437/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[64,
    366,
    419,
    57,
    45,
    5,
    382],⟨areaIndex (3,7,9),true,(8881/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[65,
    367,
    420,
    58,
    44,
    5,
    375],⟨areaIndex (4,7,9),false,(82331/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,7,9),false,(82331/200000)⟩,
    ⟨areaIndex (3,7,9),true,(8881/62500)⟩,
    ⟨areaIndex (3,5,9),false,(158437/500000)⟩,
    ⟨areaIndex (2,8,9),true,(148687/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(219769/500000)⟩,
    ⟨areaIndex (6,7,8),true,(15691/62500)⟩,
    ⟨areaIndex (4,6,7),true,(17289/125000)⟩,
    ⟨areaIndex (3,6,7),true,(139791/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[66,
    368,
    421,
    59,
    44,
    14,
    371],⟨areaIndex (5,7,9),false,(118543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[67,
    369,
    422,
    60,
    425,
    6],⟨areaIndex (7,8,9),true,(16607/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[425,
    7,
    45,
    429,
    47,
    14],⟨areaIndex (0,4,6),true,(165123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[426,
    8,
    46,
    430,
    426],⟨areaIndex (0,6,8),false,(8251/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[427,
    9,
    47,
    431,
    445,
    232],⟨areaIndex (2,6,8),false,(427323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[428,
    3,
    426,
    63,
    428],⟨areaIndex (0,7,9),false,(12261/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    58,
    65,
    433,
    463,
    423,
    47],⟨areaIndex (1,2,6),true,(128449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[427,
    402,
    25,
    0,
    46,
    34,
    396],⟨areaIndex (3,6,8),true,(180181/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,6,8),true,(180181/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128449/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(12261/20000)⟩,
    ⟨areaIndex (2,6,8),false,(427323/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(8251/15625)⟩,
    ⟨areaIndex (0,4,6),true,(165123/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(16607/100000)⟩,
    ⟨areaIndex (5,7,9),false,(118543/250000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[415,
    14,
    412,
    26,
    46,
    395,
    9],⟨areaIndex (3,6,9),true,(13391/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,5),6,4,9,true⟩,[415,
    23,
    413,
    26,
    25,
    388,
    32],⟨areaIndex (4,6,9),true,(10427/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[398,
    384,
    393,
    397,
    60,
    59,
    452],⟨areaIndex (0,2,9),true,(389357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[399,
    385,
    394,
    398,
    451,
    8,
    54],⟨areaIndex (0,6,9),true,(1861/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[400,
    386,
    395,
    399,
    59,
    57,
    436],⟨areaIndex (0,7,9),true,(20137/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[401,
    387,
    396,
    400,
    53,
    422,
    50],⟨areaIndex (1,5,9),true,(48113/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[402,
    388,
    397,
    401,
    42,
    410,
    49],⟨areaIndex (2,5,9),true,(32899/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[403,
    389,
    398,
    402,
    26,
    410,
    23],⟨areaIndex (2,6,9),true,(52797/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,6,9),true,(52797/500000)⟩,
    ⟨areaIndex (2,5,9),true,(32899/200000)⟩,
    ⟨areaIndex (1,5,9),true,(48113/250000)⟩,
    ⟨areaIndex (0,7,9),true,(20137/50000)⟩,
    ⟨areaIndex (0,6,9),true,(1861/12500)⟩,
    ⟨areaIndex (0,2,9),true,(389357/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(10427/100000)⟩,
    ⟨areaIndex (3,6,9),true,(13391/100000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[404,
    390,
    399,
    403,
    29,
    398,
    48],⟨areaIndex (5,6,9),true,(73561/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[405,
    391,
    400,
    404,
    38,
    398,
    48],⟨areaIndex (5,7,9),true,(8627/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[406,
    392,
    401,
    405,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(79343/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[395,
    17,
    393,
    42,
    454,
    63,
    45],⟨areaIndex (0,5,9),true,(136277/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[460,
    45,
    31],⟨areaIndex (0,2,3),true,(77921/250000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    416],⟨areaIndex (0,2,4),true,(372451/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    416],⟨areaIndex (0,2,5),true,(46767/125000)⟩⟩,
    .regular ⟨.polynomial 23,[463,
    450,
    30],⟨areaIndex (0,3,7),true,(325791/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,7),true,(325791/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(46767/125000)⟩,
    ⟨areaIndex (0,2,4),true,(372451/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(77921/250000)⟩,
    ⟨areaIndex (0,5,9),true,(136277/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(79343/500000)⟩,
    ⟨areaIndex (5,7,9),true,(8627/50000)⟩,
    ⟨areaIndex (5,6,9),true,(73561/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 50,[445,
    48,
    407],⟨areaIndex (0,3,8),true,(313527/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    452,
    31],⟨areaIndex (0,4,7),true,(79287/200000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    453,
    40],⟨areaIndex (0,5,7),true,(97611/250000)⟩⟩,
    .regular ⟨.polynomial 26,[448,
    15,
    395],⟨areaIndex (0,6,8),true,(2093/6250)⟩⟩,
    .regular ⟨.polynomial 59,[451,
    449,
    15],⟨areaIndex (7,8,9),false,(18819/50000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    431,
    13],⟨areaIndex (1,2,9),true,(327043/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    443,
    43],⟨areaIndex (1,3,5),true,(369551/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[444,
    434,
    23],⟨areaIndex (1,3,8),true,(366181/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,3,8),true,(366181/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(369551/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(327043/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(18819/50000)⟩,
    ⟨areaIndex (0,6,8),true,(2093/6250)⟩,
    ⟨areaIndex (0,5,7),true,(97611/250000)⟩,
    ⟨areaIndex (0,4,7),true,(79287/200000)⟩,
    ⟨areaIndex (0,3,8),true,(313527/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 31,[445,
    434,
    23],⟨areaIndex (1,3,9),true,(31991/100000)⟩⟩,
    .regular ⟨.polynomial 32,[434,
    19,
    403],⟨areaIndex (1,5,8),true,(94613/250000)⟩⟩,
    .regular ⟨.polynomial 60,[438,
    436,
    15],⟨areaIndex (1,7,9),true,(172343/500000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    405],⟨areaIndex (2,5,8),true,(203091/500000)⟩⟩,
    .regular ⟨.polynomial 51,[410,
    26,
    404],⟨areaIndex (4,6,8),true,(29027/100000)⟩⟩,
    .regular ⟨.polynomial 34,[411,
    60,
    35],⟨areaIndex (4,7,8),true,(378977/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[408,
    21,
    406],⟨areaIndex (5,6,8),true,(166561/500000)⟩⟩,
    .regular ⟨.polynomial 36,[409,
    21,
    37],⟨areaIndex (5,7,8),true,(43161/100000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,7,8),true,(43161/100000)⟩,
    ⟨areaIndex (5,6,8),true,(166561/500000)⟩,
    ⟨areaIndex (4,7,8),true,(378977/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(29027/100000)⟩,
    ⟨areaIndex (2,5,8),true,(203091/500000)⟩,
    ⟨areaIndex (1,7,9),true,(172343/500000)⟩,
    ⟨areaIndex (1,5,8),true,(94613/250000)⟩,
    ⟨areaIndex (1,3,9),true,(31991/100000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 37,[463,
    467,
    12],⟨areaIndex (6,7,8),false,(5553/12500)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    442,
    462,
    6,
    12],⟨areaIndex (0,1,9),true,(92341/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    429,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(119739/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    484],⟨areaIndex (2,3,5),true,(91701/500000)⟩⟩,
    .regular ⟨.polynomial 10,[486,
    428,
    19,
    272,
    467],⟨areaIndex (2,3,8),true,(24313/200000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    487,
    480,
    490],⟨areaIndex (0,5,8),true,(73539/500000)⟩⟩,
    .regular ⟨.polynomial 12,[208,
    18,
    488,
    473,
    469],⟨areaIndex (0,2,6),true,(114417/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    434,
    47],⟨areaIndex (0,3,9),true,(64861/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,3,9),true,(64861/500000)⟩,
    ⟨areaIndex (0,2,6),true,(114417/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(73539/500000)⟩,
    ⟨areaIndex (2,3,8),true,(24313/200000)⟩,
    ⟨areaIndex (2,3,5),true,(91701/500000)⟩,
    ⟨areaIndex (2,4,9),true,(119739/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(92341/500000)⟩,
    ⟨areaIndex (6,7,8),false,(5553/12500)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    435,
    52],⟨areaIndex (4,7,9),true,(121493/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    472],⟨areaIndex (0,3,5),true,(195307/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    434,
    473],⟨areaIndex (3,5,7),true,(50717/250000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    430,
    50],⟨areaIndex (0,4,9),true,(113907/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[479,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(84107/500000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    456,
    448,
    48],⟨areaIndex (1,4,6),true,(26873/250000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    457,
    448,
    49],⟨areaIndex (1,5,6),true,(120373/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    434,
    41,
    442,
    57],⟨areaIndex (1,4,9),true,(75187/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (1,4,9),true,(75187/500000)⟩,
    ⟨areaIndex (1,5,6),true,(120373/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(26873/250000)⟩,
    ⟨areaIndex (0,5,6),true,(84107/500000)⟩,
    ⟨areaIndex (0,4,9),true,(113907/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(50717/250000)⟩,
    ⟨areaIndex (0,3,5),true,(195307/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(121493/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 44,[246,
    18,
    284,
    62,
    15],⟨areaIndex (2,4,7),true,(62581/500000)⟩⟩,
    .regular ⟨.polynomial 45,[451,
    62,
    247,
    18,
    52],⟨areaIndex (5,6,7),true,(5251/40000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(158069/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(28087/200000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    458] ⟨areaIndex (2,3,6),true,(20951/200000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    405] ⟨areaIndex (1,2,3),true,(136529/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[511,
    463,
    483,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(146873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[506,
    457,
    10,
    16,
    505,
    27],⟨areaIndex (2,6,8),true,(152507/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,6,8),true,(152507/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(146873/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(136529/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(20951/200000)⟩,
    ⟨areaIndex (0,4,8),true,(28087/200000)⟩,
    ⟨areaIndex (3,5,6),true,(158069/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(5251/40000)⟩,
    ⟨areaIndex (2,4,7),true,(62581/500000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[507,
    458,
    11,
    17,
    40,
    463,
    13],⟨areaIndex (3,6,7),true,(28011/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[508,
    459,
    12,
    18,
    39,
    8,
    446],⟨areaIndex (4,6,7),true,(69621/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[509,
    460,
    13,
    19,
    490,
    294,
    26],⟨areaIndex (6,7,8),true,(125657/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    435,
    488,
    55,
    507,
    504],⟨areaIndex (0,3,9),false,(109819/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    436,
    489,
    56,
    510,
    4],⟨areaIndex (2,8,9),true,(1861/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    437,
    490,
    57,
    19,
    10,
    454],⟨areaIndex (3,5,9),false,(157901/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    438,
    491,
    58,
    46,
    5,
    454],⟨areaIndex (3,7,9),true,(28457/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    439,
    492,
    59,
    45,
    5,
    447],⟨areaIndex (4,7,9),false,(410351/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (4,7,9),false,(410351/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(28457/200000)⟩,
    ⟨areaIndex (3,5,9),false,(157901/500000)⟩,
    ⟨areaIndex (2,8,9),true,(1861/12500)⟩,
    ⟨areaIndex (0,3,9),false,(109819/250000)⟩,
    ⟨areaIndex (6,7,8),true,(125657/500000)⟩,
    ⟨areaIndex (4,6,7),true,(69621/500000)⟩,
    ⟨areaIndex (3,6,7),true,(28011/200000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    440,
    493,
    60,
    45,
    14,
    443],⟨areaIndex (5,7,9),false,(473051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    441,
    494,
    61,
    497,
    6],⟨areaIndex (7,8,9),true,(166281/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[497,
    7,
    46,
    501,
    48,
    14],⟨areaIndex (0,4,6),true,(209/1250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[498,
    8,
    47,
    502,
    498],⟨areaIndex (0,6,8),false,(263903/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[499,
    9,
    48,
    503,
    517,
    304],⟨areaIndex (2,6,8),false,(213211/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[500,
    3,
    498,
    64,
    500],⟨areaIndex (0,7,9),false,(612839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    505,
    535,
    495,
    48],⟨areaIndex (1,2,6),true,(32129/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[499,
    474,
    25,
    0,
    47,
    34,
    468],⟨areaIndex (3,6,8),true,(45167/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,6,8),true,(45167/250000)⟩,
    ⟨areaIndex (1,2,6),true,(32129/250000)⟩,
    ⟨areaIndex (0,7,9),false,(612839/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(213211/500000)⟩,
    ⟨areaIndex (0,6,8),false,(263903/500000)⟩,
    ⟨areaIndex (0,4,6),true,(209/1250)⟩,
    ⟨areaIndex (7,8,9),true,(166281/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(473051/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[498,
    474,
    25,
    1,
    24,
    37,
    459],⟨areaIndex (4,6,9),true,(52381/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[488,
    15,
    485,
    27,
    48,
    468,
    10],⟨areaIndex (3,6,9),true,(16787/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[470,
    456,
    465,
    469,
    61,
    60,
    524],⟨areaIndex (0,2,9),true,(78103/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[471,
    457,
    466,
    470,
    523,
    8,
    55],⟨areaIndex (0,6,9),true,(149381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[472,
    458,
    467,
    471,
    60,
    58,
    508],⟨areaIndex (0,7,9),true,(403867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[473,
    459,
    468,
    472,
    54,
    494,
    51],⟨areaIndex (1,5,9),true,(193249/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[474,
    460,
    469,
    473,
    42,
    482,
    50],⟨areaIndex (2,5,9),true,(16499/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[475,
    461,
    470,
    474,
    26,
    482,
    23],⟨areaIndex (2,6,9),true,(105711/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,6,9),true,(105711/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(16499/100000)⟩,
    ⟨areaIndex (1,5,9),true,(193249/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(403867/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(149381/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(78103/200000)⟩,
    ⟨areaIndex (3,6,9),true,(16787/125000)⟩,
    ⟨areaIndex (4,6,9),true,(52381/500000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[476,
    462,
    471,
    475,
    29,
    470,
    49],⟨areaIndex (5,6,9),true,(147439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[477,
    463,
    472,
    476,
    38,
    470,
    49],⟨areaIndex (5,7,9),true,(86499/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[478,
    464,
    473,
    477,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(79689/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[467,
    17,
    465,
    42,
    526,
    64,
    45],⟨areaIndex (0,5,9),true,(136937/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[532,
    45,
    31],⟨areaIndex (0,2,3),true,(78043/250000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    488],⟨areaIndex (0,2,4),true,(374617/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    488],⟨areaIndex (0,2,5),true,(375631/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[535,
    522,
    30],⟨areaIndex (0,3,7),true,(65211/200000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,3,7),true,(65211/200000)⟩,
    ⟨areaIndex (0,2,5),true,(375631/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(374617/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(78043/250000)⟩,
    ⟨areaIndex (0,5,9),true,(136937/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(79689/500000)⟩,
    ⟨areaIndex (5,7,9),true,(86499/500000)⟩,
    ⟨areaIndex (5,6,9),true,(147439/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 50,[517,
    48,
    479],⟨areaIndex (0,3,8),true,(157861/500000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    524,
    31],⟨areaIndex (0,4,7),true,(199721/500000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    525,
    40],⟨areaIndex (0,5,7),true,(392489/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[520,
    15,
    467],⟨areaIndex (0,6,8),true,(335381/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[523,
    521,
    15],⟨areaIndex (7,8,9),false,(375253/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    503,
    13],⟨areaIndex (1,2,9),true,(327227/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    515,
    43],⟨areaIndex (1,3,5),true,(185721/500000)⟩⟩,
    .regular ⟨.polynomial 30,[516,
    506,
    23],⟨areaIndex (1,3,8),true,(91667/250000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,3,8),true,(91667/250000)⟩,
    ⟨areaIndex (1,3,5),true,(185721/500000)⟩,
    ⟨areaIndex (1,2,9),true,(327227/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(375253/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(335381/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(392489/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(199721/500000)⟩,
    ⟨areaIndex (0,3,8),true,(157861/500000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 31,[517,
    506,
    22],⟨areaIndex (1,3,9),true,(40037/125000)⟩⟩,
    .regular ⟨.polynomial 32,[506,
    19,
    475],⟨areaIndex (1,5,8),true,(379249/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[510,
    508,
    15],⟨areaIndex (1,7,9),true,(172689/500000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    477],⟨areaIndex (2,5,8),true,(40687/100000)⟩⟩,
    .regular ⟨.polynomial 51,[482,
    27,
    476],⟨areaIndex (4,6,8),true,(145381/500000)⟩⟩,
    .regular ⟨.polynomial 34,[483,
    60,
    35],⟨areaIndex (4,7,8),true,(190387/500000)⟩⟩,
    .regular ⟨.polynomial 35,[480,
    21,
    478],⟨areaIndex (5,6,8),true,(333439/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[481,
    21,
    37],⟨areaIndex (5,7,8),true,(432279/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (5,7,8),true,(432279/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(333439/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(190387/500000)⟩,
    ⟨areaIndex (4,6,8),true,(145381/500000)⟩,
    ⟨areaIndex (2,5,8),true,(40687/100000)⟩,
    ⟨areaIndex (1,7,9),true,(172689/500000)⟩,
    ⟨areaIndex (1,5,8),true,(379249/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(40037/125000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 37,[535,
    539,
    12],⟨areaIndex (6,7,8),false,(443739/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    514,
    534,
    6,
    12],⟨areaIndex (0,1,9),true,(185687/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    501,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(120761/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    556],⟨areaIndex (2,3,5),true,(92131/500000)⟩⟩,
    .regular ⟨.polynomial 10,[558,
    500,
    19,
    344,
    539],⟨areaIndex (2,3,8),true,(121899/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    559,
    552,
    562],⟨areaIndex (0,5,8),true,(147593/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[280,
    18,
    560,
    545,
    541],⟨areaIndex (0,2,6),true,(57239/500000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    506,
    47],⟨areaIndex (0,3,9),true,(65513/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,9),true,(65513/500000)⟩,
    ⟨areaIndex (0,2,6),true,(57239/500000)⟩,
    ⟨areaIndex (0,5,8),true,(147593/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(121899/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(92131/500000)⟩,
    ⟨areaIndex (2,4,9),true,(120761/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(185687/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(443739/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    507,
    52],⟨areaIndex (4,7,9),true,(61199/500000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    544],⟨areaIndex (0,3,5),true,(197267/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    506,
    545],⟨areaIndex (3,5,7),true,(203467/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    502,
    50],⟨areaIndex (0,4,9),true,(114829/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[551,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(169101/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    528,
    520,
    48],⟨areaIndex (1,4,6),true,(107913/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    529,
    520,
    49],⟨areaIndex (1,5,6),true,(4831/40000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    506,
    41,
    514,
    57],⟨areaIndex (1,4,9),true,(151233/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (1,4,9),true,(151233/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(4831/40000)⟩,
    ⟨areaIndex (1,4,6),true,(107913/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(169101/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(114829/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(203467/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(197267/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(61199/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 44,[318,
    18,
    356,
    62,
    15],⟨areaIndex (2,4,7),true,(125979/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[523,
    62,
    319,
    18,
    52],⟨areaIndex (5,6,7),true,(65841/500000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(31771/200000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(70373/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    530] ⟨areaIndex (2,3,6),true,(104953/1000000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    477] ⟨areaIndex (1,2,3),true,(27321/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[583,
    535,
    555,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(73597/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[578,
    529,
    10,
    16,
    577,
    27],⟨areaIndex (2,6,8),true,(152649/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,6,8),true,(152649/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(73597/500000)⟩,
    ⟨areaIndex (1,2,3),true,(27321/200000)⟩,
    ⟨areaIndex (2,3,6),true,(104953/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(70373/500000)⟩,
    ⟨areaIndex (3,5,6),true,(31771/200000)⟩,
    ⟨areaIndex (5,6,7),true,(65841/500000)⟩,
    ⟨areaIndex (2,4,7),true,(125979/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[579,
    530,
    11,
    17,
    40,
    535,
    13],⟨areaIndex (3,6,7),true,(4381/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[580,
    531,
    12,
    18,
    39,
    8,
    518],⟨areaIndex (4,6,7),true,(8741/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[581,
    532,
    13,
    19,
    562,
    366,
    26],⟨areaIndex (6,7,8),true,(62861/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    507,
    560,
    55,
    579,
    576],⟨areaIndex (0,3,9),false,(219573/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    508,
    561,
    56,
    582,
    4],⟨areaIndex (2,8,9),true,(148977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    509,
    562,
    57,
    19,
    10,
    526],⟨areaIndex (3,5,9),false,(78797/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    510,
    563,
    58,
    46,
    5,
    526],⟨areaIndex (3,7,9),true,(142379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    511,
    564,
    59,
    45,
    5,
    519],⟨areaIndex (4,7,9),false,(102383/250000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,7,9),false,(102383/250000)⟩,
    ⟨areaIndex (3,7,9),true,(142379/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78797/250000)⟩,
    ⟨areaIndex (2,8,9),true,(148977/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(219573/500000)⟩,
    ⟨areaIndex (6,7,8),true,(62861/250000)⟩,
    ⟨areaIndex (4,6,7),true,(8741/62500)⟩,
    ⟨areaIndex (3,6,7),true,(4381/31250)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    512,
    565,
    60,
    45,
    14,
    515],⟨areaIndex (5,7,9),false,(59053/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    513,
    566,
    61,
    569,
    6],⟨areaIndex (7,8,9),true,(33277/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[569,
    7,
    46,
    573,
    48,
    14],⟨areaIndex (0,4,6),true,(168617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[570,
    8,
    47,
    574,
    570],⟨areaIndex (0,6,8),false,(131919/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[571,
    9,
    48,
    575,
    589,
    376],⟨areaIndex (2,6,8),false,(425807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[572,
    3,
    570,
    64,
    572],⟨areaIndex (0,7,9),false,(122547/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    577,
    607,
    567,
    48],⟨areaIndex (1,2,6),true,(2571/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[571,
    546,
    25,
    0,
    47,
    34,
    540],⟨areaIndex (3,6,8),true,(18097/100000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,6,8),true,(18097/100000)⟩,
    ⟨areaIndex (1,2,6),true,(2571/20000)⟩,
    ⟨areaIndex (0,7,9),false,(122547/200000)⟩,
    ⟨areaIndex (2,6,8),false,(425807/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(131919/250000)⟩,
    ⟨areaIndex (0,4,6),true,(168617/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(33277/200000)⟩,
    ⟨areaIndex (5,7,9),false,(59053/125000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[570,
    546,
    25,
    1,
    24,
    37,
    531],⟨areaIndex (4,6,9),true,(105057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[560,
    15,
    557,
    27,
    48,
    540,
    10],⟨areaIndex (3,6,9),true,(134547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[542,
    528,
    537,
    541,
    61,
    60,
    596],⟨areaIndex (0,2,9),true,(78243/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[543,
    529,
    538,
    542,
    595,
    8,
    55],⟨areaIndex (0,6,9),true,(149723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[544,
    530,
    539,
    543,
    60,
    58,
    580],⟨areaIndex (0,7,9),true,(404573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[545,
    531,
    540,
    544,
    54,
    566,
    51],⟨areaIndex (1,5,9),true,(3027/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[546,
    532,
    541,
    545,
    42,
    554,
    50],⟨areaIndex (2,5,9),true,(82633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[547,
    533,
    542,
    546,
    26,
    554,
    23],⟨areaIndex (2,6,9),true,(26443/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,6,9),true,(26443/250000)⟩,
    ⟨areaIndex (2,5,9),true,(82633/500000)⟩,
    ⟨areaIndex (1,5,9),true,(3027/15625)⟩,
    ⟨areaIndex (0,7,9),true,(404573/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(149723/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(78243/200000)⟩,
    ⟨areaIndex (3,6,9),true,(134547/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(105057/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[548,
    534,
    543,
    547,
    29,
    542,
    49],⟨areaIndex (5,6,9),true,(36909/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[549,
    535,
    544,
    548,
    38,
    542,
    49],⟨areaIndex (5,7,9),true,(21653/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[550,
    536,
    545,
    549,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(7991/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[539,
    17,
    537,
    42,
    598,
    64,
    45],⟨areaIndex (0,5,9),true,(5493/40000)⟩⟩,
    .regular ⟨.polynomial 20,[604,
    45,
    31],⟨areaIndex (0,2,3),true,(312431/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    560],⟨areaIndex (0,2,4),true,(75219/200000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    560],⟨areaIndex (0,2,5),true,(376579/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[607,
    594,
    30],⟨areaIndex (0,3,7),true,(20387/62500)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,3,7),true,(20387/62500)⟩,
    ⟨areaIndex (0,2,5),true,(376579/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(75219/200000)⟩,
    ⟨areaIndex (0,2,3),true,(312431/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(5493/40000)⟩,
    ⟨areaIndex (6,7,9),true,(7991/50000)⟩,
    ⟨areaIndex (5,7,9),true,(21653/125000)⟩,
    ⟨areaIndex (5,6,9),true,(36909/250000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 50,[589,
    48,
    551],⟨areaIndex (0,3,8),true,(158513/500000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    596,
    31],⟨areaIndex (0,4,7),true,(401473/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    597,
    40],⟨areaIndex (0,5,7),true,(393783/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[592,
    15,
    539],⟨areaIndex (0,6,8),true,(335723/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[595,
    593,
    15],⟨areaIndex (7,8,9),false,(374547/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    575,
    13],⟨areaIndex (1,2,9),true,(163661/500000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    587,
    43],⟨areaIndex (1,3,5),true,(37263/100000)⟩⟩,
    .regular ⟨.polynomial 30,[588,
    578,
    23],⟨areaIndex (1,3,8),true,(36697/100000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,3,8),true,(36697/100000)⟩,
    ⟨areaIndex (1,3,5),true,(37263/100000)⟩,
    ⟨areaIndex (1,2,9),true,(163661/500000)⟩,
    ⟨areaIndex (7,8,9),false,(374547/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(335723/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(393783/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(401473/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(158513/500000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 31,[589,
    578,
    22],⟨areaIndex (1,3,9),true,(320547/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[578,
    19,
    547],⟨areaIndex (1,5,8),true,(23733/62500)⟩⟩,
    .regular ⟨.polynomial 60,[582,
    580,
    15],⟨areaIndex (1,7,9),true,(17291/50000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    549],⟨areaIndex (2,5,8),true,(407243/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[554,
    27,
    548],⟨areaIndex (4,6,8),true,(291057/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[555,
    60,
    35],⟨areaIndex (4,7,8),true,(381783/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[552,
    21,
    550],⟨areaIndex (5,6,8),true,(83409/250000)⟩⟩,
    .regular ⟨.polynomial 36,[553,
    21,
    37],⟨areaIndex (5,7,8),true,(432609/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (5,7,8),true,(432609/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(83409/250000)⟩,
    ⟨areaIndex (4,7,8),true,(381783/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(291057/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(407243/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(17291/50000)⟩,
    ⟨areaIndex (1,5,8),true,(23733/62500)⟩,
    ⟨areaIndex (1,3,9),true,(320547/1000000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 37,[607,
    611,
    12],⟨areaIndex (6,7,8),false,(443397/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    586,
    606,
    6,
    12],⟨areaIndex (0,1,9),true,(93161/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    573,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(60669/500000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    628],⟨areaIndex (2,3,5),true,(46189/250000)⟩⟩,
    .regular ⟨.polynomial 10,[630,
    572,
    19,
    416,
    611],⟨areaIndex (2,3,8),true,(61049/500000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    631,
    624,
    634],⟨areaIndex (0,5,8),true,(36977/250000)⟩⟩,
    .regular ⟨.polynomial 12,[352,
    18,
    632,
    617,
    613],⟨areaIndex (0,2,6),true,(114519/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    578,
    47],⟨areaIndex (0,3,9),true,(26359/200000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,3,9),true,(26359/200000)⟩,
    ⟨areaIndex (0,2,6),true,(114519/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(36977/250000)⟩,
    ⟨areaIndex (2,3,8),true,(61049/500000)⟩,
    ⟨areaIndex (2,3,5),true,(46189/250000)⟩,
    ⟨areaIndex (2,4,9),true,(60669/500000)⟩,
    ⟨areaIndex (0,1,9),true,(93161/500000)⟩,
    ⟨areaIndex (6,7,8),false,(443397/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    579,
    52],⟨areaIndex (4,7,9),true,(122907/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    616],⟨areaIndex (0,3,5),true,(39693/200000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    578,
    617],⟨areaIndex (3,5,7),true,(50949/250000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    574,
    50],⟨areaIndex (0,4,9),true,(115369/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[623,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(84841/500000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    600,
    592,
    48],⟨areaIndex (1,4,6),true,(108181/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    601,
    592,
    49],⟨areaIndex (1,5,6),true,(24207/200000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    578,
    41,
    586,
    57],⟨areaIndex (1,4,9),true,(151743/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (1,4,9),true,(151743/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(24207/200000)⟩,
    ⟨areaIndex (1,4,6),true,(108181/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(84841/500000)⟩,
    ⟨areaIndex (0,4,9),true,(115369/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(50949/250000)⟩,
    ⟨areaIndex (0,3,5),true,(39693/200000)⟩,
    ⟨areaIndex (4,7,9),true,(122907/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 44,[390,
    18,
    428,
    62,
    15],⟨areaIndex (2,4,7),true,(31621/250000)⟩⟩,
    .regular ⟨.polynomial 45,[595,
    62,
    391,
    18,
    52],⟨areaIndex (5,6,7),true,(65973/500000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(159341/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(70463/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    602] ⟨areaIndex (2,3,6),true,(21011/200000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    549] ⟨areaIndex (1,2,3),true,(27329/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[655,
    607,
    627,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(147381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[650,
    601,
    10,
    16,
    649,
    27],⟨areaIndex (2,6,8),true,(152731/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,6,8),true,(152731/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(147381/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(27329/200000)⟩,
    ⟨areaIndex (2,3,6),true,(21011/200000)⟩,
    ⟨areaIndex (0,4,8),true,(70463/500000)⟩,
    ⟨areaIndex (3,5,6),true,(159341/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(65973/500000)⟩,
    ⟨areaIndex (2,4,7),true,(31621/250000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[651,
    602,
    11,
    17,
    40,
    607,
    13],⟨areaIndex (3,6,7),true,(140267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[652,
    603,
    12,
    18,
    39,
    8,
    590],⟨areaIndex (4,6,7),true,(7013/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[653,
    604,
    13,
    19,
    634,
    438,
    26],⟨areaIndex (6,7,8),true,(251513/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    579,
    632,
    55,
    651,
    648],⟨areaIndex (0,3,9),false,(439081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    580,
    633,
    56,
    654,
    4],⟨areaIndex (2,8,9),true,(149029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    581,
    634,
    57,
    19,
    10,
    598],⟨areaIndex (3,5,9),false,(12593/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    582,
    635,
    58,
    46,
    5,
    598],⟨areaIndex (3,7,9),true,(142429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    583,
    636,
    59,
    45,
    5,
    591],⟨areaIndex (4,7,9),false,(102253/250000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,7,9),false,(102253/250000)⟩,
    ⟨areaIndex (3,7,9),true,(142429/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(12593/40000)⟩,
    ⟨areaIndex (2,8,9),true,(149029/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(439081/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(251513/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(7013/50000)⟩,
    ⟨areaIndex (3,6,7),true,(140267/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    584,
    637,
    60,
    45,
    14,
    587],⟨areaIndex (5,7,9),false,(472051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    585,
    638,
    61,
    641,
    6],⟨areaIndex (7,8,9),true,(83219/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[641,
    7,
    46,
    645,
    48,
    14],⟨areaIndex (0,4,6),true,(6783/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[642,
    8,
    47,
    646,
    642],⟨areaIndex (0,6,8),false,(527607/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[643,
    9,
    48,
    647,
    661,
    448],⟨areaIndex (2,6,8),false,(106347/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[644,
    3,
    642,
    64,
    644],⟨areaIndex (0,7,9),false,(306341/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    649,
    679,
    639,
    48],⟨areaIndex (1,2,6),true,(16071/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[643,
    618,
    25,
    0,
    47,
    34,
    612],⟨areaIndex (3,6,8),true,(181151/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,6,8),true,(181151/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(16071/125000)⟩,
    ⟨areaIndex (0,7,9),false,(306341/500000)⟩,
    ⟨areaIndex (2,6,8),false,(106347/250000)⟩,
    ⟨areaIndex (0,6,8),false,(527607/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(6783/40000)⟩,
    ⟨areaIndex (7,8,9),true,(83219/500000)⟩,
    ⟨areaIndex (5,7,9),false,(472051/1000000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[642,
    618,
    25,
    1,
    24,
    37,
    603],⟨areaIndex (4,6,9),true,(26307/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[632,
    15,
    629,
    27,
    48,
    612,
    10],⟨areaIndex (3,6,9),true,(13471/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[614,
    600,
    609,
    613,
    61,
    60,
    668],⟨areaIndex (0,2,9),true,(78329/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[615,
    601,
    610,
    614,
    667,
    8,
    55],⟨areaIndex (0,6,9),true,(29991/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[616,
    602,
    611,
    615,
    60,
    58,
    652],⟨areaIndex (0,7,9),true,(12657/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[617,
    603,
    612,
    616,
    54,
    638,
    51],⟨areaIndex (1,5,9),true,(7761/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[618,
    604,
    613,
    617,
    42,
    626,
    50],⟨areaIndex (2,5,9),true,(165421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[619,
    605,
    614,
    618,
    26,
    626,
    23],⟨areaIndex (2,6,9),true,(21161/200000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,6,9),true,(21161/200000)⟩,
    ⟨areaIndex (2,5,9),true,(165421/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(7761/40000)⟩,
    ⟨areaIndex (0,7,9),true,(12657/31250)⟩,
    ⟨areaIndex (0,6,9),true,(29991/200000)⟩,
    ⟨areaIndex (0,2,9),true,(78329/200000)⟩,
    ⟨areaIndex (3,6,9),true,(13471/100000)⟩,
    ⟨areaIndex (4,6,9),true,(26307/250000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[620,
    606,
    615,
    619,
    29,
    614,
    49],⟨areaIndex (5,6,9),true,(147757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[621,
    607,
    616,
    620,
    38,
    614,
    49],⟨areaIndex (5,7,9),true,(86671/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[622,
    608,
    617,
    621,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(80053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[611,
    17,
    609,
    42,
    670,
    64,
    45],⟨areaIndex (0,5,9),true,(34391/250000)⟩⟩,
    .regular ⟨.polynomial 20,[676,
    45,
    31],⟨areaIndex (0,2,3),true,(156287/500000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    632],⟨areaIndex (0,2,4),true,(188547/500000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    632],⟨areaIndex (0,2,5),true,(377201/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[679,
    666,
    30],⟨areaIndex (0,3,7),true,(326267/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,3,7),true,(326267/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(377201/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(188547/500000)⟩,
    ⟨areaIndex (0,2,3),true,(156287/500000)⟩,
    ⟨areaIndex (0,5,9),true,(34391/250000)⟩,
    ⟨areaIndex (6,7,9),true,(80053/500000)⟩,
    ⟨areaIndex (5,7,9),true,(86671/500000)⟩,
    ⟨areaIndex (5,6,9),true,(147757/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 50,[661,
    48,
    623],⟨areaIndex (0,3,8),true,(63559/200000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    668,
    31],⟨areaIndex (0,4,7),true,(80567/200000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    669,
    40],⟨areaIndex (0,5,7),true,(98657/250000)⟩⟩,
    .regular ⟨.polynomial 26,[664,
    15,
    611],⟨areaIndex (0,6,8),true,(67191/200000)⟩⟩,
    .regular ⟨.polynomial 59,[667,
    665,
    15],⟨areaIndex (7,8,9),false,(23381/62500)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    647,
    13],⟨areaIndex (1,2,9),true,(327373/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    659,
    43],⟨areaIndex (1,3,5),true,(5834/15625)⟩⟩,
    .regular ⟨.polynomial 30,[660,
    650,
    23],⟨areaIndex (1,3,8),true,(367151/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,3,8),true,(367151/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(5834/15625)⟩,
    ⟨areaIndex (1,2,9),true,(327373/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(23381/62500)⟩,
    ⟨areaIndex (0,6,8),true,(67191/200000)⟩,
    ⟨areaIndex (0,5,7),true,(98657/250000)⟩,
    ⟨areaIndex (0,4,7),true,(80567/200000)⟩,
    ⟨areaIndex (0,3,8),true,(63559/200000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 31,[661,
    650,
    22],⟨areaIndex (1,3,9),true,(32071/100000)⟩⟩,
    .regular ⟨.polynomial 32,[650,
    19,
    619],⟨areaIndex (1,5,8),true,(15201/40000)⟩⟩,
    .regular ⟨.polynomial 60,[654,
    652,
    15],⟨areaIndex (1,7,9),true,(173053/500000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    621],⟨areaIndex (2,5,8),true,(8149/20000)⟩⟩,
    .regular ⟨.polynomial 51,[626,
    27,
    620],⟨areaIndex (4,6,8),true,(72807/250000)⟩⟩,
    .regular ⟨.polynomial 34,[627,
    60,
    35],⟨areaIndex (4,7,8),true,(76469/200000)⟩⟩,
    .regular ⟨.polynomial 35,[624,
    21,
    622],⟨areaIndex (5,6,8),true,(333757/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[625,
    21,
    37],⟨areaIndex (5,7,8),true,(21639/50000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (5,7,8),true,(21639/50000)⟩,
    ⟨areaIndex (5,6,8),true,(333757/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(76469/200000)⟩,
    ⟨areaIndex (4,6,8),true,(72807/250000)⟩,
    ⟨areaIndex (2,5,8),true,(8149/20000)⟩,
    ⟨areaIndex (1,7,9),true,(173053/500000)⟩,
    ⟨areaIndex (1,5,8),true,(15201/40000)⟩,
    ⟨areaIndex (1,3,9),true,(32071/100000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 37,[679,
    683,
    12],⟨areaIndex (6,7,8),false,(88633/200000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    658,
    678,
    6,
    12],⟨areaIndex (0,1,9),true,(18673/100000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    645,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(121677/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    700],⟨areaIndex (2,3,5),true,(185049/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[702,
    644,
    19,
    488,
    683],⟨areaIndex (2,3,8),true,(61107/500000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    703,
    696,
    706],⟨areaIndex (0,5,8),true,(18513/125000)⟩⟩,
    .regular ⟨.polynomial 12,[424,
    18,
    704,
    689,
    685],⟨areaIndex (0,2,6),true,(114547/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    650,
    47],⟨areaIndex (0,3,9),true,(132267/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,3,9),true,(132267/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114547/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(18513/125000)⟩,
    ⟨areaIndex (2,3,8),true,(61107/500000)⟩,
    ⟨areaIndex (2,3,5),true,(185049/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(121677/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(18673/100000)⟩,
    ⟨areaIndex (6,7,8),false,(88633/200000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    651,
    52],⟨areaIndex (4,7,9),true,(123209/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    688],⟨areaIndex (0,3,5),true,(99603/500000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    650,
    689],⟨areaIndex (3,5,7),true,(50997/250000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    646,
    50],⟨areaIndex (0,4,9),true,(1157/10000)⟩⟩,
    .regular ⟨.polynomial 58,[695,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(85033/500000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    672,
    664,
    48],⟨areaIndex (1,4,6),true,(108351/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    673,
    664,
    49],⟨areaIndex (1,5,6),true,(24241/200000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    650,
    41,
    658,
    57],⟨areaIndex (1,4,9),true,(152053/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (1,4,9),true,(152053/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(24241/200000)⟩,
    ⟨areaIndex (1,4,6),true,(108351/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(85033/500000)⟩,
    ⟨areaIndex (0,4,9),true,(1157/10000)⟩,
    ⟨areaIndex (3,5,7),true,(50997/250000)⟩,
    ⟨areaIndex (0,3,5),true,(99603/500000)⟩,
    ⟨areaIndex (4,7,9),true,(123209/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 44,[462,
    18,
    500,
    62,
    15],⟨areaIndex (2,4,7),true,(25359/200000)⟩⟩,
    .regular ⟨.polynomial 45,[667,
    62,
    463,
    18,
    52],⟨areaIndex (5,6,7),true,(132119/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(159643/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(35257/250000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    674] ⟨areaIndex (2,3,6),true,(105111/1000000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    621] ⟨areaIndex (1,2,3),true,(68333/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[727,
    679,
    699,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(147489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[722,
    673,
    10,
    16,
    721,
    27],⟨areaIndex (2,6,8),true,(152779/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (2,6,8),true,(152779/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(147489/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(68333/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105111/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(35257/250000)⟩,
    ⟨areaIndex (3,5,6),true,(159643/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(132119/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(25359/200000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[723,
    674,
    11,
    17,
    40,
    679,
    13],⟨areaIndex (3,6,7),true,(17539/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[724,
    675,
    12,
    18,
    39,
    8,
    662],⟨areaIndex (4,6,7),true,(35131/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[725,
    676,
    13,
    19,
    706,
    510,
    26],⟨areaIndex (6,7,8),true,(7861/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    651,
    704,
    55,
    723,
    720],⟨areaIndex (0,3,9),false,(439047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    652,
    705,
    56,
    726,
    4],⟨areaIndex (2,8,9),true,(2329/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    653,
    706,
    57,
    19,
    10,
    670],⟨areaIndex (3,5,9),false,(157303/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    654,
    707,
    58,
    46,
    5,
    670],⟨areaIndex (3,7,9),true,(17807/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    655,
    708,
    59,
    45,
    5,
    663],⟨areaIndex (4,7,9),false,(408677/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (4,7,9),false,(408677/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(17807/125000)⟩,
    ⟨areaIndex (3,5,9),false,(157303/500000)⟩,
    ⟨areaIndex (2,8,9),true,(2329/15625)⟩,
    ⟨areaIndex (0,3,9),false,(439047/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(7861/31250)⟩,
    ⟨areaIndex (4,6,7),true,(35131/250000)⟩,
    ⟨areaIndex (3,6,7),true,(17539/125000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    656,
    709,
    60,
    45,
    14,
    659],⟨areaIndex (5,7,9),false,(471819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    657,
    710,
    61,
    713,
    6],⟨areaIndex (7,8,9),true,(166467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[713,
    7,
    46,
    717,
    48,
    14],⟨areaIndex (0,4,6),true,(170217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[714,
    8,
    47,
    718,
    714],⟨areaIndex (0,6,8),false,(32973/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[715,
    9,
    48,
    719,
    733,
    520],⟨areaIndex (2,6,8),false,(425103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[716,
    3,
    714,
    64,
    716],⟨areaIndex (0,7,9),false,(612653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    721,
    751,
    711,
    48],⟨areaIndex (1,2,6),true,(128577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[715,
    690,
    25,
    0,
    47,
    34,
    684],⟨areaIndex (3,6,8),true,(22657/125000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,6,8),true,(22657/125000)⟩,
    ⟨areaIndex (1,2,6),true,(128577/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(612653/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(425103/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(32973/62500)⟩,
    ⟨areaIndex (0,4,6),true,(170217/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166467/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(471819/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[714,
    690,
    25,
    1,
    24,
    37,
    675],⟨areaIndex (4,6,9),true,(105331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[704,
    15,
    701,
    27,
    48,
    684,
    10],⟨areaIndex (3,6,9),true,(4213/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[686,
    672,
    681,
    685,
    61,
    60,
    740],⟨areaIndex (0,2,9),true,(78383/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[687,
    673,
    682,
    686,
    739,
    8,
    55],⟨areaIndex (0,6,9),true,(150111/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[688,
    674,
    683,
    687,
    60,
    58,
    724],⟨areaIndex (0,7,9),true,(81063/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[689,
    675,
    684,
    688,
    54,
    710,
    51],⟨areaIndex (1,5,9),true,(194211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[690,
    676,
    685,
    689,
    42,
    698,
    50],⟨areaIndex (2,5,9),true,(16551/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[691,
    677,
    686,
    690,
    26,
    698,
    23],⟨areaIndex (2,6,9),true,(105823/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (2,6,9),true,(105823/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(16551/100000)⟩,
    ⟨areaIndex (1,5,9),true,(194211/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(81063/200000)⟩,
    ⟨areaIndex (0,6,9),true,(150111/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(78383/200000)⟩,
    ⟨areaIndex (3,6,9),true,(4213/31250)⟩,
    ⟨areaIndex (4,6,9),true,(105331/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[692,
    678,
    687,
    691,
    29,
    686,
    49],⟨areaIndex (5,6,9),true,(147833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[693,
    679,
    688,
    692,
    38,
    686,
    49],⟨areaIndex (5,7,9),true,(173407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[694,
    680,
    689,
    693,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(2503/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[683,
    17,
    681,
    42,
    742,
    64,
    45],⟨areaIndex (0,5,9),true,(137717/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[748,
    45,
    31],⟨areaIndex (0,2,3),true,(156329/500000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    704],⟨areaIndex (0,2,4),true,(94441/250000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    704],⟨areaIndex (0,2,5),true,(377613/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[751,
    738,
    30],⟨areaIndex (0,3,7),true,(40789/125000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,3,7),true,(40789/125000)⟩,
    ⟨areaIndex (0,2,5),true,(377613/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(94441/250000)⟩,
    ⟨areaIndex (0,2,3),true,(156329/500000)⟩,
    ⟨areaIndex (0,5,9),true,(137717/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(2503/15625)⟩,
    ⟨areaIndex (5,7,9),true,(173407/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(147833/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 50,[733,
    48,
    695],⟨areaIndex (0,3,8),true,(318267/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    740,
    31],⟨areaIndex (0,4,7),true,(403741/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    741,
    40],⟨areaIndex (0,5,7),true,(79037/200000)⟩⟩,
    .regular ⟨.polynomial 26,[736,
    15,
    683],⟨areaIndex (0,6,8),true,(336111/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[739,
    737,
    15],⟨areaIndex (7,8,9),false,(74761/200000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    719,
    13],⟨areaIndex (1,2,9),true,(1637/5000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    731,
    43],⟨areaIndex (1,3,5),true,(46731/125000)⟩⟩,
    .regular ⟨.polynomial 30,[732,
    722,
    23],⟨areaIndex (1,3,8),true,(45907/125000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (1,3,8),true,(45907/125000)⟩,
    ⟨areaIndex (1,3,5),true,(46731/125000)⟩,
    ⟨areaIndex (1,2,9),true,(1637/5000)⟩,
    ⟨areaIndex (7,8,9),false,(74761/200000)⟩,
    ⟨areaIndex (0,6,8),true,(336111/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(79037/200000)⟩,
    ⟨areaIndex (0,4,7),true,(403741/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(318267/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 31,[733,
    722,
    22],⟨areaIndex (1,3,9),true,(20051/62500)⟩⟩,
    .regular ⟨.polynomial 32,[722,
    19,
    691],⟨areaIndex (1,5,8),true,(380211/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[726,
    724,
    15],⟨areaIndex (1,7,9),true,(21637/62500)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    693],⟨areaIndex (2,5,8),true,(203783/500000)⟩⟩,
    .regular ⟨.polynomial 51,[698,
    27,
    692],⟨areaIndex (4,6,8),true,(291331/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[699,
    60,
    35],⟨areaIndex (4,7,8),true,(95669/250000)⟩⟩,
    .regular ⟨.polynomial 35,[696,
    21,
    694],⟨areaIndex (5,6,8),true,(333833/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[697,
    21,
    37],⟨areaIndex (5,7,8),true,(216437/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (5,7,8),true,(216437/500000)⟩,
    ⟨areaIndex (5,6,8),true,(333833/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(95669/250000)⟩,
    ⟨areaIndex (4,6,8),true,(291331/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(203783/500000)⟩,
    ⟨areaIndex (1,7,9),true,(21637/62500)⟩,
    ⟨areaIndex (1,5,8),true,(380211/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(20051/62500)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 37,[751,
    755,
    12],⟨areaIndex (6,7,8),false,(443009/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    730,
    750,
    6,
    12],⟨areaIndex (0,1,9),true,(186969/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    717,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(121883/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    772],⟨areaIndex (2,3,5),true,(23153/125000)⟩⟩,
    .regular ⟨.polynomial 10,[774,
    716,
    19,
    560,
    755],⟨areaIndex (2,3,8),true,(61143/500000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    775,
    768,
    778],⟨areaIndex (0,5,8),true,(74113/500000)⟩⟩,
    .regular ⟨.polynomial 12,[496,
    18,
    776,
    761,
    757],⟨areaIndex (0,2,6),true,(57283/500000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    722,
    47],⟨areaIndex (0,3,9),true,(26513/200000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,3,9),true,(26513/200000)⟩,
    ⟨areaIndex (0,2,6),true,(57283/500000)⟩,
    ⟨areaIndex (0,5,8),true,(74113/500000)⟩,
    ⟨areaIndex (2,3,8),true,(61143/500000)⟩,
    ⟨areaIndex (2,3,5),true,(23153/125000)⟩,
    ⟨areaIndex (2,4,9),true,(121883/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(186969/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(443009/1000000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    723,
    52],⟨areaIndex (4,7,9),true,(24679/200000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    760],⟨areaIndex (0,3,5),true,(49919/250000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    722,
    761],⟨areaIndex (3,5,7),true,(40821/200000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    718,
    50],⟨areaIndex (0,4,9),true,(28977/250000)⟩⟩,
    .regular ⟨.polynomial 58,[767,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(170319/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    744,
    736,
    48],⟨areaIndex (1,4,6),true,(108461/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    745,
    736,
    49],⟨areaIndex (1,5,6),true,(121317/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    722,
    41,
    730,
    57],⟨areaIndex (1,4,9),true,(76123/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (1,4,9),true,(76123/500000)⟩,
    ⟨areaIndex (1,5,6),true,(121317/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(108461/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170319/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(28977/250000)⟩,
    ⟨areaIndex (3,5,7),true,(40821/200000)⟩,
    ⟨areaIndex (0,3,5),true,(49919/250000)⟩,
    ⟨areaIndex (4,7,9),true,(24679/200000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 44,[534,
    18,
    572,
    62,
    15],⟨areaIndex (2,4,7),true,(7937/62500)⟩⟩,
    .regular ⟨.polynomial 45,[739,
    62,
    535,
    18,
    52],⟨areaIndex (5,6,7),true,(66117/500000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(39959/250000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(141089/1000000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    746] ⟨areaIndex (2,3,6),true,(21029/200000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    693] ⟨areaIndex (1,2,3),true,(68339/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[799,
    751,
    771,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(29511/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[794,
    745,
    10,
    16,
    793,
    27],⟨areaIndex (2,6,8),true,(19101/125000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,6,8),true,(19101/125000)⟩,
    ⟨areaIndex (2,3,9),true,(29511/200000)⟩,
    ⟨areaIndex (1,2,3),true,(68339/500000)⟩,
    ⟨areaIndex (2,3,6),true,(21029/200000)⟩,
    ⟨areaIndex (0,4,8),true,(141089/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(39959/250000)⟩,
    ⟨areaIndex (5,6,7),true,(66117/500000)⟩,
    ⟨areaIndex (2,4,7),true,(7937/62500)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[795,
    746,
    11,
    17,
    40,
    751,
    13],⟨areaIndex (3,6,7),true,(140339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[796,
    747,
    12,
    18,
    39,
    8,
    734],⟨areaIndex (4,6,7),true,(70349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[797,
    748,
    13,
    19,
    778,
    582,
    26],⟨areaIndex (6,7,8),true,(125787/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    723,
    776,
    55,
    795,
    792],⟨areaIndex (0,3,9),false,(439027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    724,
    777,
    56,
    798,
    4],⟨areaIndex (2,8,9),true,(149073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    725,
    778,
    57,
    19,
    10,
    742],⟨areaIndex (3,5,9),false,(314469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    726,
    779,
    58,
    46,
    5,
    742],⟨areaIndex (3,7,9),true,(142473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    727,
    780,
    59,
    45,
    5,
    735],⟨areaIndex (4,7,9),false,(408459/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (4,7,9),false,(408459/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(142473/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(314469/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(149073/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(439027/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(125787/500000)⟩,
    ⟨areaIndex (4,6,7),true,(70349/500000)⟩,
    ⟨areaIndex (3,6,7),true,(140339/1000000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    728,
    781,
    60,
    45,
    14,
    731],⟨areaIndex (5,7,9),false,(471671/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    729,
    782,
    61,
    785,
    6],⟨areaIndex (7,8,9),true,(166483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[785,
    7,
    46,
    789,
    48,
    14],⟨areaIndex (0,4,6),true,(34129/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[786,
    8,
    47,
    790,
    786],⟨areaIndex (0,6,8),false,(263773/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[787,
    9,
    48,
    791,
    805,
    592],⟨areaIndex (2,6,8),false,(26557/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[788,
    3,
    786,
    64,
    788],⟨areaIndex (0,7,9),false,(612637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    793,
    823,
    783,
    48],⟨areaIndex (1,2,6),true,(64291/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[787,
    762,
    25,
    0,
    47,
    34,
    756],⟨areaIndex (3,6,8),true,(181321/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (3,6,8),true,(181321/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(64291/500000)⟩,
    ⟨areaIndex (0,7,9),false,(612637/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(26557/62500)⟩,
    ⟨areaIndex (0,6,8),false,(263773/500000)⟩,
    ⟨areaIndex (0,4,6),true,(34129/200000)⟩,
    ⟨areaIndex (7,8,9),true,(166483/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(471671/1000000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[786,
    762,
    25,
    1,
    24,
    37,
    747],⟨areaIndex (4,6,9),true,(52697/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[776,
    15,
    773,
    27,
    48,
    756,
    10],⟨areaIndex (3,6,9),true,(26977/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[758,
    744,
    753,
    757,
    61,
    60,
    812],⟨areaIndex (0,2,9),true,(392089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[759,
    745,
    754,
    758,
    811,
    8,
    55],⟨areaIndex (0,6,9),true,(30043/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[760,
    746,
    755,
    759,
    60,
    58,
    796],⟨areaIndex (0,7,9),true,(81101/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[761,
    747,
    756,
    760,
    54,
    782,
    51],⟨areaIndex (1,5,9),true,(194329/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[762,
    748,
    757,
    761,
    42,
    770,
    50],⟨areaIndex (2,5,9),true,(82781/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[763,
    749,
    758,
    762,
    26,
    770,
    23],⟨areaIndex (2,6,9),true,(52917/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,6,9),true,(52917/500000)⟩,
    ⟨areaIndex (2,5,9),true,(82781/500000)⟩,
    ⟨areaIndex (1,5,9),true,(194329/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(81101/200000)⟩,
    ⟨areaIndex (0,6,9),true,(30043/200000)⟩,
    ⟨areaIndex (0,2,9),true,(392089/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(26977/200000)⟩,
    ⟨areaIndex (4,6,9),true,(52697/500000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[764,
    750,
    759,
    763,
    29,
    758,
    49],⟨areaIndex (5,6,9),true,(147881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[765,
    751,
    760,
    764,
    38,
    758,
    49],⟨areaIndex (5,7,9),true,(43361/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[766,
    752,
    761,
    765,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(40061/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[755,
    17,
    753,
    42,
    814,
    64,
    45],⟨areaIndex (0,5,9),true,(17227/125000)⟩⟩,
    .regular ⟨.polynomial 20,[820,
    45,
    31],⟨areaIndex (0,2,3),true,(312711/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    776],⟨areaIndex (0,2,4),true,(378211/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    776],⟨areaIndex (0,2,5),true,(75577/200000)⟩⟩,
    .regular ⟨.polynomial 23,[823,
    810,
    30],⟨areaIndex (0,3,7),true,(326339/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,3,7),true,(326339/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(75577/200000)⟩,
    ⟨areaIndex (0,2,4),true,(378211/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(312711/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(17227/125000)⟩,
    ⟨areaIndex (6,7,9),true,(40061/250000)⟩,
    ⟨areaIndex (5,7,9),true,(43361/250000)⟩,
    ⟨areaIndex (5,6,9),true,(147881/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 50,[805,
    48,
    767],⟨areaIndex (0,3,8),true,(63713/200000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    812,
    31],⟨areaIndex (0,4,7),true,(404343/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    813,
    40],⟨areaIndex (0,5,7),true,(395553/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[808,
    15,
    755],⟨areaIndex (0,6,8),true,(67243/200000)⟩⟩,
    .regular ⟨.polynomial 59,[811,
    809,
    15],⟨areaIndex (7,8,9),false,(74723/200000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    791,
    13],⟨areaIndex (1,2,9),true,(40927/125000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    803,
    43],⟨areaIndex (1,3,5),true,(374153/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[804,
    794,
    23],⟨areaIndex (1,3,8),true,(367321/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (1,3,8),true,(367321/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(374153/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(40927/125000)⟩,
    ⟨areaIndex (7,8,9),false,(74723/200000)⟩,
    ⟨areaIndex (0,6,8),true,(67243/200000)⟩,
    ⟨areaIndex (0,5,7),true,(395553/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(404343/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(63713/200000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 31,[805,
    794,
    22],⟨areaIndex (1,3,9),true,(64177/200000)⟩⟩,
    .regular ⟨.polynomial 32,[794,
    19,
    763],⟨areaIndex (1,5,8),true,(380329/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[798,
    796,
    15],⟨areaIndex (1,7,9),true,(86561/250000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    765],⟨areaIndex (2,5,8),true,(81527/200000)⟩⟩,
    .regular ⟨.polynomial 51,[770,
    27,
    764],⟨areaIndex (4,6,8),true,(145697/500000)⟩⟩,
    .regular ⟨.polynomial 34,[771,
    60,
    35],⟨areaIndex (4,7,8),true,(191439/500000)⟩⟩,
    .regular ⟨.polynomial 35,[768,
    21,
    766],⟨areaIndex (5,6,8),true,(333881/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[769,
    21,
    37],⟨areaIndex (5,7,8),true,(432927/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (5,7,8),true,(432927/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(333881/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(191439/500000)⟩,
    ⟨areaIndex (4,6,8),true,(145697/500000)⟩,
    ⟨areaIndex (2,5,8),true,(81527/200000)⟩,
    ⟨areaIndex (1,7,9),true,(86561/250000)⟩,
    ⟨areaIndex (1,5,8),true,(380329/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(64177/200000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.polynomial 37,[823,
    827,
    12],⟨areaIndex (6,7,8),false,(88581/200000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    802,
    822,
    6,
    12],⟨areaIndex (0,1,9),true,(46781/250000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    789,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(122013/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    844],⟨areaIndex (2,3,5),true,(37067/200000)⟩⟩,
    .regular ⟨.polynomial 10,[846,
    788,
    19,
    632,
    827],⟨areaIndex (2,3,8),true,(30583/250000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    847,
    840,
    850],⟨areaIndex (0,5,8),true,(148303/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[568,
    18,
    848,
    833,
    829],⟨areaIndex (0,2,6),true,(114579/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    794,
    47],⟨areaIndex (0,3,9),true,(33189/250000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,3,9),true,(33189/250000)⟩,
    ⟨areaIndex (0,2,6),true,(114579/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(148303/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(30583/250000)⟩,
    ⟨areaIndex (2,3,5),true,(37067/200000)⟩,
    ⟨areaIndex (2,4,9),true,(122013/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(46781/250000)⟩,
    ⟨areaIndex (6,7,8),false,(88581/200000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    795,
    52],⟨areaIndex (4,7,9),true,(123513/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    832],⟨areaIndex (0,3,5),true,(199979/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    794,
    833],⟨areaIndex (3,5,7),true,(204177/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    790,
    50],⟨areaIndex (0,4,9),true,(58021/500000)⟩⟩,
    .regular ⟨.polynomial 58,[839,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(170487/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    816,
    808,
    48],⟨areaIndex (1,4,6),true,(108533/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    817,
    808,
    49],⟨areaIndex (1,5,6),true,(12139/100000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    794,
    41,
    802,
    57],⟨areaIndex (1,4,9),true,(152367/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (1,4,9),true,(152367/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(12139/100000)⟩,
    ⟨areaIndex (1,4,6),true,(108533/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170487/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(58021/500000)⟩,
    ⟨areaIndex (3,5,7),true,(204177/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(199979/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(123513/1000000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.polynomial 44,[606,
    18,
    644,
    62,
    15],⟨areaIndex (2,4,7),true,(127119/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[811,
    62,
    607,
    18,
    52],⟨areaIndex (5,6,7),true,(132309/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(159959/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(70563/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    818] ⟨areaIndex (2,3,6),true,(21033/200000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    765] ⟨areaIndex (1,2,3),true,(34171/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[871,
    823,
    843,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(147597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[866,
    817,
    10,
    16,
    865,
    27],⟨areaIndex (2,6,8),true,(76413/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (2,6,8),true,(76413/500000)⟩,
    ⟨areaIndex (2,3,9),true,(147597/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(34171/250000)⟩,
    ⟨areaIndex (2,3,6),true,(21033/200000)⟩,
    ⟨areaIndex (0,4,8),true,(70563/500000)⟩,
    ⟨areaIndex (3,5,6),true,(159959/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(132309/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(127119/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[867,
    818,
    11,
    17,
    40,
    823,
    13],⟨areaIndex (3,6,7),true,(28071/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[868,
    819,
    12,
    18,
    39,
    8,
    806],⟨areaIndex (4,6,7),true,(140813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[869,
    820,
    13,
    19,
    850,
    654,
    26],⟨areaIndex (6,7,8),true,(62897/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    795,
    848,
    55,
    867,
    864],⟨areaIndex (0,3,9),false,(54877/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    796,
    849,
    56,
    870,
    4],⟨areaIndex (2,8,9),true,(74541/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    797,
    850,
    57,
    19,
    10,
    814],⟨areaIndex (3,5,9),false,(314383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    798,
    851,
    58,
    46,
    5,
    814],⟨areaIndex (3,7,9),true,(71241/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    799,
    852,
    59,
    45,
    5,
    807],⟨areaIndex (4,7,9),false,(204159/500000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,7,9),false,(204159/500000)⟩,
    ⟨areaIndex (3,7,9),true,(71241/500000)⟩,
    ⟨areaIndex (3,5,9),false,(314383/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(74541/500000)⟩,
    ⟨areaIndex (0,3,9),false,(54877/125000)⟩,
    ⟨areaIndex (6,7,8),true,(62897/250000)⟩,
    ⟨areaIndex (4,6,7),true,(140813/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(28071/200000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    800,
    853,
    60,
    45,
    14,
    803],⟨areaIndex (5,7,9),false,(58947/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    801,
    854,
    61,
    857,
    6],⟨areaIndex (7,8,9),true,(166493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[857,
    7,
    46,
    861,
    48,
    14],⟨areaIndex (0,4,6),true,(170929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[858,
    8,
    47,
    862,
    858],⟨areaIndex (0,6,8),false,(131883/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[859,
    9,
    48,
    863,
    877,
    664],⟨areaIndex (2,6,8),false,(26549/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[860,
    3,
    858,
    64,
    860],⟨areaIndex (0,7,9),false,(612627/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    865,
    895,
    855,
    48],⟨areaIndex (1,2,6),true,(25717/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[859,
    834,
    25,
    0,
    47,
    34,
    828],⟨areaIndex (3,6,8),true,(90681/500000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (3,6,8),true,(90681/500000)⟩,
    ⟨areaIndex (1,2,6),true,(25717/200000)⟩,
    ⟨areaIndex (0,7,9),false,(612627/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(26549/62500)⟩,
    ⟨areaIndex (0,6,8),false,(131883/250000)⟩,
    ⟨areaIndex (0,4,6),true,(170929/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166493/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(58947/125000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[858,
    834,
    25,
    1,
    24,
    37,
    819],⟨areaIndex (4,6,9),true,(52717/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[848,
    15,
    845,
    27,
    48,
    828,
    10],⟨areaIndex (3,6,9),true,(13493/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[830,
    816,
    825,
    829,
    61,
    60,
    884],⟨areaIndex (0,2,9),true,(392203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[831,
    817,
    826,
    830,
    883,
    8,
    55],⟨areaIndex (0,6,9),true,(30057/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[832,
    818,
    827,
    831,
    60,
    58,
    868],⟨areaIndex (0,7,9),true,(40563/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[833,
    819,
    828,
    832,
    54,
    854,
    51],⟨areaIndex (1,5,9),true,(48601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[834,
    820,
    829,
    833,
    42,
    842,
    50],⟨areaIndex (2,5,9),true,(82797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[835,
    821,
    830,
    834,
    26,
    842,
    23],⟨areaIndex (2,6,9),true,(105841/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (2,6,9),true,(105841/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(82797/500000)⟩,
    ⟨areaIndex (1,5,9),true,(48601/250000)⟩,
    ⟨areaIndex (0,7,9),true,(40563/100000)⟩,
    ⟨areaIndex (0,6,9),true,(30057/200000)⟩,
    ⟨areaIndex (0,2,9),true,(392203/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(13493/100000)⟩,
    ⟨areaIndex (4,6,9),true,(52717/500000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[836,
    822,
    831,
    835,
    29,
    830,
    49],⟨areaIndex (5,6,9),true,(147911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[837,
    823,
    832,
    836,
    38,
    830,
    49],⟨areaIndex (5,7,9),true,(173467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[838,
    824,
    833,
    837,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(80139/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[827,
    17,
    825,
    42,
    886,
    64,
    45],⟨areaIndex (0,5,9),true,(137881/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[892,
    45,
    31],⟨areaIndex (0,2,3),true,(39093/125000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    848],⟨areaIndex (0,2,4),true,(94627/250000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    848],⟨areaIndex (0,2,5),true,(189033/500000)⟩⟩,
    .regular ⟨.polynomial 23,[895,
    882,
    30],⟨areaIndex (0,3,7),true,(65271/200000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (0,3,7),true,(65271/200000)⟩,
    ⟨areaIndex (0,2,5),true,(189033/500000)⟩,
    ⟨areaIndex (0,2,4),true,(94627/250000)⟩,
    ⟨areaIndex (0,2,3),true,(39093/125000)⟩,
    ⟨areaIndex (0,5,9),true,(137881/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80139/500000)⟩,
    ⟨areaIndex (5,7,9),true,(173467/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(147911/1000000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.polynomial 50,[877,
    48,
    839],⟨areaIndex (0,3,8),true,(79689/250000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    884,
    31],⟨areaIndex (0,4,7),true,(202371/500000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    885,
    40],⟨areaIndex (0,5,7),true,(98949/250000)⟩⟩,
    .regular ⟨.polynomial 26,[880,
    15,
    827],⟨areaIndex (0,6,8),true,(67257/200000)⟩⟩,
    .regular ⟨.polynomial 59,[883,
    881,
    15],⟨areaIndex (7,8,9),false,(37349/100000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    863,
    13],⟨areaIndex (1,2,9),true,(163713/500000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    875,
    43],⟨areaIndex (1,3,5),true,(374349/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[876,
    866,
    23],⟨areaIndex (1,3,8),true,(183681/500000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (1,3,8),true,(183681/500000)⟩,
    ⟨areaIndex (1,3,5),true,(374349/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(163713/500000)⟩,
    ⟨areaIndex (7,8,9),false,(37349/100000)⟩,
    ⟨areaIndex (0,6,8),true,(67257/200000)⟩,
    ⟨areaIndex (0,5,7),true,(98949/250000)⟩,
    ⟨areaIndex (0,4,7),true,(202371/500000)⟩,
    ⟨areaIndex (0,3,8),true,(79689/250000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.polynomial 31,[877,
    866,
    22],⟨areaIndex (1,3,9),true,(32093/100000)⟩⟩,
    .regular ⟨.polynomial 32,[866,
    19,
    835],⟨areaIndex (1,5,8),true,(95101/250000)⟩⟩,
    .regular ⟨.polynomial 60,[870,
    868,
    15],⟨areaIndex (1,7,9),true,(173139/500000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    837],⟨areaIndex (2,5,8),true,(101919/250000)⟩⟩,
    .regular ⟨.polynomial 51,[842,
    27,
    836],⟨areaIndex (4,6,8),true,(145717/500000)⟩⟩,
    .regular ⟨.polynomial 34,[843,
    60,
    35],⟨areaIndex (4,7,8),true,(191503/500000)⟩⟩,
    .regular ⟨.polynomial 35,[840,
    21,
    838],⟨areaIndex (5,6,8),true,(333911/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[841,
    21,
    37],⟨areaIndex (5,7,8),true,(1353/3125)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (5,7,8),true,(1353/3125)⟩,
    ⟨areaIndex (5,6,8),true,(333911/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(191503/500000)⟩,
    ⟨areaIndex (4,6,8),true,(145717/500000)⟩,
    ⟨areaIndex (2,5,8),true,(101919/250000)⟩,
    ⟨areaIndex (1,7,9),true,(173139/500000)⟩,
    ⟨areaIndex (1,5,8),true,(95101/250000)⟩,
    ⟨areaIndex (1,3,9),true,(32093/100000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.polynomial 37,[895,
    899,
    12],⟨areaIndex (6,7,8),false,(88567/200000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    874,
    894,
    6,
    12],⟨areaIndex (0,1,9),true,(187227/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    861,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(7631/62500)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    916],⟨areaIndex (2,3,5),true,(37081/200000)⟩⟩,
    .regular ⟨.polynomial 10,[918,
    860,
    19,
    704,
    899],⟨areaIndex (2,3,8),true,(122361/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    919,
    912,
    922],⟨areaIndex (0,5,8),true,(148353/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[640,
    18,
    920,
    905,
    901],⟨areaIndex (0,2,6),true,(114587/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    866,
    47],⟨areaIndex (0,3,9),true,(1661/12500)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (0,3,9),true,(1661/12500)⟩,
    ⟨areaIndex (0,2,6),true,(114587/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(148353/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122361/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(37081/200000)⟩,
    ⟨areaIndex (2,4,9),true,(7631/62500)⟩,
    ⟨areaIndex (0,1,9),true,(187227/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(88567/200000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    867,
    52],⟨areaIndex (4,7,9),true,(30897/250000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    904],⟨areaIndex (0,3,5),true,(12511/62500)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    866,
    905],⟨areaIndex (3,5,7),true,(204223/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    862,
    50],⟨areaIndex (0,4,9),true,(116129/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[911,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(170599/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    888,
    880,
    48],⟨areaIndex (1,4,6),true,(108579/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    889,
    880,
    49],⟨areaIndex (1,5,6),true,(60719/500000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    866,
    41,
    874,
    57],⟨areaIndex (1,4,9),true,(38111/250000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (1,4,9),true,(38111/250000)⟩,
    ⟨areaIndex (1,5,6),true,(60719/500000)⟩,
    ⟨areaIndex (1,4,6),true,(108579/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170599/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(116129/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(204223/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(12511/62500)⟩,
    ⟨areaIndex (4,7,9),true,(30897/250000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.polynomial 44,[678,
    18,
    716,
    62,
    15],⟨areaIndex (2,4,7),true,(63601/500000)⟩⟩,
    .regular ⟨.polynomial 45,[883,
    62,
    679,
    18,
    52],⟨areaIndex (5,6,7),true,(132359/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(160039/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(141149/1000000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    890] ⟨areaIndex (2,3,6),true,(105177/1000000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    837] ⟨areaIndex (1,2,3),true,(8543/62500)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[943,
    895,
    915,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(147623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[938,
    889,
    10,
    16,
    937,
    27],⟨areaIndex (2,6,8),true,(152837/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (2,6,8),true,(152837/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(147623/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(8543/62500)⟩,
    ⟨areaIndex (2,3,6),true,(105177/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(141149/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(160039/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(132359/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(63601/500000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[939,
    890,
    11,
    17,
    40,
    895,
    13],⟨areaIndex (3,6,7),true,(70183/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[940,
    891,
    12,
    18,
    39,
    8,
    878],⟨areaIndex (4,6,7),true,(140889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[941,
    892,
    13,
    19,
    922,
    726,
    26],⟨areaIndex (6,7,8),true,(251597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    867,
    920,
    55,
    939,
    936],⟨areaIndex (0,3,9),false,(439009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    868,
    921,
    56,
    942,
    4],⟨areaIndex (2,8,9),true,(4659/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    869,
    922,
    57,
    19,
    10,
    886],⟨areaIndex (3,5,9),false,(314327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    870,
    923,
    58,
    46,
    5,
    886],⟨areaIndex (3,7,9),true,(142489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    871,
    924,
    59,
    45,
    5,
    879],⟨areaIndex (4,7,9),false,(12757/31250)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (4,7,9),false,(12757/31250)⟩,
    ⟨areaIndex (3,7,9),true,(142489/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(314327/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(4659/31250)⟩,
    ⟨areaIndex (0,3,9),false,(439009/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(251597/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(140889/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70183/500000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    872,
    925,
    60,
    45,
    14,
    875],⟨areaIndex (5,7,9),false,(235757/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    873,
    926,
    61,
    929,
    6],⟨areaIndex (7,8,9),true,(166499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[929,
    7,
    46,
    933,
    48,
    14],⟨areaIndex (0,4,6),true,(85559/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[930,
    8,
    47,
    934,
    930],⟨areaIndex (0,6,8),false,(527523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[931,
    9,
    48,
    935,
    949,
    736],⟨areaIndex (2,6,8),false,(212349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[932,
    3,
    930,
    64,
    932],⟨areaIndex (0,7,9),false,(612621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    937,
    967,
    927,
    48],⟨areaIndex (1,2,6),true,(128587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[931,
    906,
    25,
    0,
    47,
    34,
    900],⟨areaIndex (3,6,8),true,(45347/250000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (3,6,8),true,(45347/250000)⟩,
    ⟨areaIndex (1,2,6),true,(128587/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(612621/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(212349/500000)⟩,
    ⟨areaIndex (0,6,8),false,(527523/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(85559/500000)⟩,
    ⟨areaIndex (7,8,9),true,(166499/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(235757/500000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[930,
    906,
    25,
    1,
    24,
    37,
    891],⟨areaIndex (4,6,9),true,(5273/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[920,
    15,
    917,
    27,
    48,
    900,
    10],⟨areaIndex (3,6,9),true,(1687/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[902,
    888,
    897,
    901,
    61,
    60,
    956],⟨areaIndex (0,2,9),true,(392277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[903,
    889,
    898,
    902,
    955,
    8,
    55],⟨areaIndex (0,6,9),true,(150331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[904,
    890,
    899,
    903,
    60,
    58,
    940],⟨areaIndex (0,7,9),true,(25357/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[905,
    891,
    900,
    904,
    54,
    926,
    51],⟨areaIndex (1,5,9),true,(194453/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[906,
    892,
    901,
    905,
    42,
    914,
    50],⟨areaIndex (2,5,9),true,(82807/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[907,
    893,
    902,
    906,
    26,
    914,
    23],⟨areaIndex (2,6,9),true,(21169/200000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (2,6,9),true,(21169/200000)⟩,
    ⟨areaIndex (2,5,9),true,(82807/500000)⟩,
    ⟨areaIndex (1,5,9),true,(194453/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(25357/62500)⟩,
    ⟨areaIndex (0,6,9),true,(150331/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(392277/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(1687/12500)⟩,
    ⟨areaIndex (4,6,9),true,(5273/50000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[908,
    894,
    903,
    907,
    29,
    902,
    49],⟨areaIndex (5,6,9),true,(147931/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[909,
    895,
    904,
    908,
    38,
    902,
    49],⟨areaIndex (5,7,9),true,(173481/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[910,
    896,
    905,
    909,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(1603/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[899,
    17,
    897,
    42,
    958,
    64,
    45],⟨areaIndex (0,5,9),true,(137923/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[964,
    45,
    31],⟨areaIndex (0,2,3),true,(78191/250000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    920],⟨areaIndex (0,2,4),true,(75741/200000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    920],⟨areaIndex (0,2,5),true,(189093/500000)⟩⟩,
    .regular ⟨.polynomial 23,[967,
    954,
    30],⟨areaIndex (0,3,7),true,(163183/500000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (0,3,7),true,(163183/500000)⟩,
    ⟨areaIndex (0,2,5),true,(189093/500000)⟩,
    ⟨areaIndex (0,2,4),true,(75741/200000)⟩,
    ⟨areaIndex (0,2,3),true,(78191/250000)⟩,
    ⟨areaIndex (0,5,9),true,(137923/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(1603/10000)⟩,
    ⟨areaIndex (5,7,9),true,(173481/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(147931/1000000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.polynomial 50,[949,
    48,
    911],⟨areaIndex (0,3,8),true,(1993/6250)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    956,
    31],⟨areaIndex (0,4,7),true,(405007/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    957,
    40],⟨areaIndex (0,5,7),true,(197979/500000)⟩⟩,
    .regular ⟨.polynomial 26,[952,
    15,
    899],⟨areaIndex (0,6,8),true,(336331/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[955,
    953,
    15],⟨areaIndex (7,8,9),false,(11669/31250)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    935,
    13],⟨areaIndex (1,2,9),true,(40929/125000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    947,
    43],⟨areaIndex (1,3,5),true,(374477/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[948,
    938,
    23],⟨areaIndex (1,3,8),true,(91847/250000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (1,3,8),true,(91847/250000)⟩,
    ⟨areaIndex (1,3,5),true,(374477/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(40929/125000)⟩,
    ⟨areaIndex (7,8,9),false,(11669/31250)⟩,
    ⟨areaIndex (0,6,8),true,(336331/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(197979/500000)⟩,
    ⟨areaIndex (0,4,7),true,(405007/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(1993/6250)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.polynomial 31,[949,
    938,
    22],⟨areaIndex (1,3,9),true,(1003/3125)⟩⟩,
    .regular ⟨.polynomial 32,[938,
    19,
    907],⟨areaIndex (1,5,8),true,(380453/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[942,
    940,
    15],⟨areaIndex (1,7,9),true,(3463/10000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    909],⟨areaIndex (2,5,8),true,(203851/500000)⟩⟩,
    .regular ⟨.polynomial 51,[914,
    27,
    908],⟨areaIndex (4,6,8),true,(14573/50000)⟩⟩,
    .regular ⟨.polynomial 34,[915,
    60,
    35],⟨areaIndex (4,7,8),true,(383087/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[912,
    21,
    910],⟨areaIndex (5,6,8),true,(333931/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[913,
    21,
    37],⟨areaIndex (5,7,8),true,(21649/50000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (5,7,8),true,(21649/50000)⟩,
    ⟨areaIndex (5,6,8),true,(333931/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(383087/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(14573/50000)⟩,
    ⟨areaIndex (2,5,8),true,(203851/500000)⟩,
    ⟨areaIndex (1,7,9),true,(3463/10000)⟩,
    ⟨areaIndex (1,5,8),true,(380453/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(1003/3125)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.polynomial 37,[967,
    971,
    12],⟨areaIndex (6,7,8),false,(442789/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    946,
    966,
    6,
    12],⟨areaIndex (0,1,9),true,(93647/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    933,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(2443/20000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    988],⟨areaIndex (2,3,5),true,(3709/20000)⟩⟩,
    .regular ⟨.polynomial 10,[990,
    932,
    19,
    776,
    971],⟨areaIndex (2,3,8),true,(122379/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    991,
    984,
    994],⟨areaIndex (0,5,8),true,(29677/200000)⟩⟩,
    .regular ⟨.polynomial 12,[712,
    18,
    992,
    977,
    973],⟨areaIndex (0,2,6),true,(114593/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    34,
    938,
    47],⟨areaIndex (0,3,9),true,(66481/500000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (0,3,9),true,(66481/500000)⟩,
    ⟨areaIndex (0,2,6),true,(114593/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(29677/200000)⟩,
    ⟨areaIndex (2,3,8),true,(122379/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(3709/20000)⟩,
    ⟨areaIndex (2,4,9),true,(2443/20000)⟩,
    ⟨areaIndex (0,1,9),true,(93647/500000)⟩,
    ⟨areaIndex (6,7,8),false,(442789/1000000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 40,[68,
    49,
    35,
    939,
    52],⟨areaIndex (4,7,9),true,(61819/500000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    976],⟨areaIndex (0,3,5),true,(100153/500000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    938,
    977],⟨areaIndex (3,5,7),true,(102127/500000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    934,
    50],⟨areaIndex (0,4,9),true,(58093/500000)⟩⟩,
    .regular ⟨.polynomial 58,[983,
    13,
    24,
    66,
    11],⟨areaIndex (0,5,6),true,(10667/62500)⟩⟩,
    .regular ⟨.polynomial 54,[46,
    16,
    960,
    952,
    48],⟨areaIndex (1,4,6),true,(108611/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[47,
    15,
    961,
    952,
    49],⟨areaIndex (1,5,6),true,(12147/100000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    938,
    41,
    946,
    57],⟨areaIndex (1,4,9),true,(30499/200000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (1,4,9),true,(30499/200000)⟩,
    ⟨areaIndex (1,5,6),true,(12147/100000)⟩,
    ⟨areaIndex (1,4,6),true,(108611/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(10667/62500)⟩,
    ⟨areaIndex (0,4,9),true,(58093/500000)⟩,
    ⟨areaIndex (3,5,7),true,(102127/500000)⟩,
    ⟨areaIndex (0,3,5),true,(100153/500000)⟩,
    ⟨areaIndex (4,7,9),true,(61819/500000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.polynomial 44,[750,
    18,
    788,
    62,
    15],⟨areaIndex (2,4,7),true,(15907/125000)⟩⟩,
    .regular ⟨.polynomial 45,[955,
    62,
    751,
    18,
    52],⟨areaIndex (5,6,7),true,(16549/125000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    19,
    50,
    0,
    17],⟨areaIndex (3,5,6),true,(160091/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    55] ⟨areaIndex (0,4,8),true,(35291/250000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    962] ⟨areaIndex (2,3,6),true,(52593/500000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    909] ⟨areaIndex (1,2,3),true,(136691/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1015,
    967,
    987,
    20,
    41,
    0,
    17],⟨areaIndex (2,3,9),true,(3691/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[1010,
    961,
    10,
    16,
    1009,
    27],⟨areaIndex (2,6,8),true,(38211/250000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (2,6,8),true,(38211/250000)⟩,
    ⟨areaIndex (2,3,9),true,(3691/25000)⟩,
    ⟨areaIndex (1,2,3),true,(136691/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52593/500000)⟩,
    ⟨areaIndex (0,4,8),true,(35291/250000)⟩,
    ⟨areaIndex (3,5,6),true,(160091/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(16549/125000)⟩,
    ⟨areaIndex (2,4,7),true,(15907/125000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1011,
    962,
    11,
    17,
    40,
    967,
    13],⟨areaIndex (3,6,7),true,(140373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1012,
    963,
    12,
    18,
    39,
    8,
    950],⟨areaIndex (4,6,7),true,(140939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1013,
    964,
    13,
    19,
    994,
    798,
    26],⟨areaIndex (6,7,8),true,(125801/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    939,
    992,
    55,
    1011,
    1008],⟨areaIndex (0,3,9),false,(87801/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[64,
    940,
    993,
    56,
    1014,
    4],⟨areaIndex (2,8,9),true,(37273/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[65,
    941,
    994,
    57,
    19,
    10,
    958],⟨areaIndex (3,5,9),false,(31429/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[66,
    942,
    995,
    58,
    46,
    5,
    958],⟨areaIndex (3,7,9),true,(142493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[67,
    943,
    996,
    59,
    45,
    5,
    951],⟨areaIndex (4,7,9),false,(204081/500000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (4,7,9),false,(204081/500000)⟩,
    ⟨areaIndex (3,7,9),true,(142493/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(31429/100000)⟩,
    ⟨areaIndex (2,8,9),true,(37273/250000)⟩,
    ⟨areaIndex (0,3,9),false,(87801/200000)⟩,
    ⟨areaIndex (6,7,8),true,(125801/500000)⟩,
    ⟨areaIndex (4,6,7),true,(140939/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(140373/1000000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[68,
    944,
    997,
    60,
    45,
    14,
    947],⟨areaIndex (5,7,9),false,(471473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[69,
    945,
    998,
    61,
    1001,
    6],⟨areaIndex (7,8,9),true,(83251/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[1001,
    7,
    46,
    1005,
    48,
    14],⟨areaIndex (0,4,6),true,(171243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1002,
    8,
    47,
    1006,
    1002],⟨areaIndex (0,6,8),false,(263759/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1003,
    9,
    48,
    1007,
    1021,
    808],⟨areaIndex (2,6,8),false,(212321/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[1004,
    3,
    1002,
    64,
    1004],⟨areaIndex (0,7,9),false,(306309/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    59,
    66,
    1009,
    1039,
    999,
    48],⟨areaIndex (1,2,6),true,(32147/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1003,
    978,
    25,
    0,
    47,
    34,
    972],⟨areaIndex (3,6,8),true,(45351/250000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (3,6,8),true,(45351/250000)⟩,
    ⟨areaIndex (1,2,6),true,(32147/250000)⟩,
    ⟨areaIndex (0,7,9),false,(306309/500000)⟩,
    ⟨areaIndex (2,6,8),false,(212321/500000)⟩,
    ⟨areaIndex (0,6,8),false,(263759/500000)⟩,
    ⟨areaIndex (0,4,6),true,(171243/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(83251/500000)⟩,
    ⟨areaIndex (5,7,9),false,(471473/1000000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1002,
    978,
    25,
    1,
    24,
    37,
    963],⟨areaIndex (4,6,9),true,(105477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[992,
    15,
    989,
    27,
    48,
    972,
    10],⟨areaIndex (3,6,9),true,(6749/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[974,
    960,
    969,
    973,
    61,
    60,
    1028],⟨areaIndex (0,2,9),true,(15693/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[975,
    961,
    970,
    974,
    1027,
    8,
    55],⟨areaIndex (0,6,9),true,(150361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[976,
    962,
    971,
    975,
    60,
    58,
    1012],⟨areaIndex (0,7,9),true,(202883/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[977,
    963,
    972,
    976,
    54,
    998,
    51],⟨areaIndex (1,5,9),true,(48621/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[978,
    964,
    973,
    977,
    42,
    986,
    50],⟨areaIndex (2,5,9),true,(82813/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[979,
    965,
    974,
    978,
    26,
    986,
    23],⟨areaIndex (2,6,9),true,(13231/125000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (2,6,9),true,(13231/125000)⟩,
    ⟨areaIndex (2,5,9),true,(82813/500000)⟩,
    ⟨areaIndex (1,5,9),true,(48621/250000)⟩,
    ⟨areaIndex (0,7,9),true,(202883/500000)⟩,
    ⟨areaIndex (0,6,9),true,(150361/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(15693/40000)⟩,
    ⟨areaIndex (3,6,9),true,(6749/50000)⟩,
    ⟨areaIndex (4,6,9),true,(105477/1000000)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[980,
    966,
    975,
    979,
    29,
    974,
    49],⟨areaIndex (5,6,9),true,(18493/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[981,
    967,
    976,
    980,
    38,
    974,
    49],⟨areaIndex (5,7,9),true,(17349/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[982,
    968,
    977,
    981,
    25,
    24,
    23],⟨areaIndex (6,7,9),true,(80157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[971,
    17,
    969,
    42,
    1030,
    64,
    45],⟨areaIndex (0,5,9),true,(137951/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1036,
    45,
    31],⟨areaIndex (0,2,3),true,(312779/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    992],⟨areaIndex (0,2,4),true,(94709/250000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    47,
    992],⟨areaIndex (0,2,5),true,(75653/200000)⟩⟩,
    .regular ⟨.polynomial 23,[1039,
    1026,
    30],⟨areaIndex (0,3,7),true,(326373/1000000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (0,3,7),true,(326373/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(75653/200000)⟩,
    ⟨areaIndex (0,2,4),true,(94709/250000)⟩,
    ⟨areaIndex (0,2,3),true,(312779/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(137951/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80157/500000)⟩,
    ⟨areaIndex (5,7,9),true,(17349/100000)⟩,
    ⟨areaIndex (5,6,9),true,(18493/125000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.polynomial 50,[1021,
    48,
    983],⟨areaIndex (0,3,8),true,(159481/500000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    1028,
    31],⟨areaIndex (0,4,7),true,(202591/500000)⟩⟩,
    .regular ⟨.polynomial 25,[45,
    1029,
    40],⟨areaIndex (0,5,7),true,(12377/31250)⟩⟩,
    .regular ⟨.polynomial 26,[1024,
    15,
    971],⟨areaIndex (0,6,8),true,(336361/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1027,
    1025,
    15],⟨areaIndex (7,8,9),false,(186677/500000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    1007,
    13],⟨areaIndex (1,2,9),true,(81859/250000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    1019,
    43],⟨areaIndex (1,3,5),true,(374561/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1020,
    1010,
    23],⟨areaIndex (1,3,8),true,(91851/250000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (1,3,8),true,(91851/250000)⟩,
    ⟨areaIndex (1,3,5),true,(374561/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(81859/250000)⟩,
    ⟨areaIndex (7,8,9),false,(186677/500000)⟩,
    ⟨areaIndex (0,6,8),true,(336361/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(12377/31250)⟩,
    ⟨areaIndex (0,4,7),true,(202591/500000)⟩,
    ⟨areaIndex (0,3,8),true,(159481/500000)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.polynomial 31,[1021,
    1010,
    22],⟨areaIndex (1,3,9),true,(16049/50000)⟩⟩,
    .regular ⟨.polynomial 32,[1010,
    19,
    979],⟨areaIndex (1,5,8),true,(95121/250000)⟩⟩,
    .regular ⟨.polynomial 60,[1014,
    1012,
    15],⟨areaIndex (1,7,9),true,(173157/500000)⟩⟩,
    .regular ⟨.polynomial 33,[38,
    20,
    981],⟨areaIndex (2,5,8),true,(203859/500000)⟩⟩,
    .regular ⟨.polynomial 51,[986,
    27,
    980],⟨areaIndex (4,6,8),true,(291477/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[987,
    60,
    35],⟨areaIndex (4,7,8),true,(19157/50000)⟩⟩,
    .regular ⟨.polynomial 35,[984,
    21,
    982],⟨areaIndex (5,6,8),true,(41743/125000)⟩⟩,
    .regular ⟨.polynomial 36,[985,
    21,
    37],⟨areaIndex (5,7,8),true,(13531/31250)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (5,7,8),true,(13531/31250)⟩,
    ⟨areaIndex (5,6,8),true,(41743/125000)⟩,
    ⟨areaIndex (4,7,8),true,(19157/50000)⟩,
    ⟨areaIndex (4,6,8),true,(291477/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(203859/500000)⟩,
    ⟨areaIndex (1,7,9),true,(173157/500000)⟩,
    ⟨areaIndex (1,5,8),true,(95121/250000)⟩,
    ⟨areaIndex (1,3,9),true,(16049/50000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 37,[1039,
    1043,
    12],⟨areaIndex (6,7,8),false,(442759/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    1018,
    1038,
    6,
    12],⟨areaIndex (0,1,9),true,(93669/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    1005,
    62,
    51,
    46],⟨areaIndex (2,4,9),true,(24437/200000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    70,
    1060],⟨areaIndex (2,3,5),true,(185479/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1062,
    1004,
    19,
    848,
    1043],⟨areaIndex (2,3,8),true,(15299/125000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    57,
    1063,
    1056,
    1066],⟨areaIndex (0,5,8),true,(74203/500000)⟩⟩,
    .regular ⟨.polynomial 62,[71,
    10,
    1064,
    1016,
    1065],⟨areaIndex (2,6,8),true,(152847/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[785,
    19,
    1065,
    1050,
    1046],⟨areaIndex (0,2,6),true,(28649/250000)⟩⟩]
def state123 : List Endpoint := [⟨areaIndex (0,2,6),true,(28649/250000)⟩,
    ⟨areaIndex (2,6,8),true,(152847/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(74203/500000)⟩,
    ⟨areaIndex (2,3,8),true,(15299/125000)⟩,
    ⟨areaIndex (2,3,5),true,(185479/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(24437/200000)⟩,
    ⟨areaIndex (0,1,9),true,(93669/500000)⟩,
    ⟨areaIndex (6,7,8),false,(442759/1000000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.regular ⟨.polynomial 63,[1066,
    992,
    1045,
    1,
    44],⟨areaIndex (2,8,9),true,(74547/500000)⟩⟩,
    .regular ⟨.polynomial 40,[69,
    50,
    36,
    1012,
    49],⟨areaIndex (0,3,9),true,(26603/200000)⟩⟩,
    .regular ⟨.polynomial 40,[70,
    51,
    37,
    1013,
    54],⟨areaIndex (4,7,9),true,(12367/100000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    5,
    26,
    24,
    1050],⟨areaIndex (0,3,5),true,(200391/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[28,
    12,
    25,
    1012,
    1051],⟨areaIndex (3,5,7),true,(204273/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[33,
    2,
    40,
    1008,
    52],⟨areaIndex (0,4,9),true,(1816/15625)⟩⟩,
    .regular ⟨.polynomial 58,[1057,
    15,
    26,
    68,
    13],⟨areaIndex (0,5,6),true,(170721/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[1055,
    999,
    1052,
    60,
    51],⟨areaIndex (7,8,9),true,(20813/125000)⟩⟩]
def state124 : List Endpoint := [⟨areaIndex (7,8,9),true,(20813/125000)⟩,
    ⟨areaIndex (0,5,6),true,(170721/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(1816/15625)⟩,
    ⟨areaIndex (3,5,7),true,(204273/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(200391/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(12367/100000)⟩,
    ⟨areaIndex (0,3,9),true,(26603/200000)⟩,
    ⟨areaIndex (2,8,9),true,(74547/500000)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.polynomial 54,[49,
    19,
    1035,
    1027,
    51],⟨areaIndex (1,4,6),true,(108631/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[50,
    18,
    1036,
    1027,
    52],⟨areaIndex (1,5,6),true,(121491/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[25,
    1013,
    44,
    1021,
    60],⟨areaIndex (1,4,9),true,(9533/62500)⟩⟩,
    .regular ⟨.polynomial 44,[825,
    21,
    863,
    65,
    18],⟨areaIndex (2,4,7),true,(31823/250000)⟩⟩,
    .regular ⟨.polynomial 45,[1030,
    65,
    826,
    21,
    55],⟨areaIndex (5,6,7),true,(66207/500000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    22,
    53,
    0,
    20],⟨areaIndex (3,5,6),true,(1281/8000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [25,
    58] ⟨areaIndex (0,4,8),true,(70587/500000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [70,
    1037] ⟨areaIndex (2,3,6),true,(105191/1000000)⟩]
def state125 : List Endpoint := [⟨areaIndex (2,3,6),true,(105191/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(70587/500000)⟩,
    ⟨areaIndex (3,5,6),true,(1281/8000)⟩,
    ⟨areaIndex (5,6,7),true,(66207/500000)⟩,
    ⟨areaIndex (2,4,7),true,(31823/250000)⟩,
    ⟨areaIndex (1,4,9),true,(9533/62500)⟩,
    ⟨areaIndex (1,5,6),true,(121491/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(108631/1000000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [34,
    984] ⟨areaIndex (1,2,3),true,(136693/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1090,
    1042,
    1062,
    23,
    44,
    0,
    20],⟨areaIndex (2,3,9),true,(147651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[1085,
    1036,
    11,
    18,
    1084,
    30],⟨areaIndex (2,6,8),true,(152849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1086,
    1037,
    12,
    19,
    43,
    1042,
    14],⟨areaIndex (3,6,7),true,(140377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1087,
    1038,
    13,
    20,
    42,
    8,
    1025],⟨areaIndex (4,6,7),true,(35243/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1088,
    1039,
    14,
    21,
    1069,
    873,
    29],⟨areaIndex (6,7,8),true,(50321/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[66,
    1014,
    1067,
    58,
    1086,
    1083],⟨areaIndex (0,3,9),false,(219501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[67,
    1015,
    1068,
    59,
    19,
    9,
    1032],⟨areaIndex (3,5,9),false,(157133/500000)⟩⟩]
def state126 : List Endpoint := [⟨areaIndex (3,5,9),false,(157133/500000)⟩,
    ⟨areaIndex (0,3,9),false,(219501/500000)⟩,
    ⟨areaIndex (6,7,8),true,(50321/200000)⟩,
    ⟨areaIndex (4,6,7),true,(35243/250000)⟩,
    ⟨areaIndex (3,6,7),true,(140377/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(152849/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(147651/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(136693/1000000)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[68,
    1016,
    1069,
    60,
    48,
    4,
    1032],⟨areaIndex (3,7,9),true,(28499/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[69,
    1017,
    1070,
    61,
    47,
    4,
    1025],⟨areaIndex (4,7,9),false,(204061/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[70,
    1018,
    1071,
    62,
    47,
    13,
    1021],⟨areaIndex (5,7,9),false,(235723/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[1074,
    5,
    47,
    1078,
    49,
    12],⟨areaIndex (0,4,6),true,(6853/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1075,
    6,
    48,
    1079,
    1075],⟨areaIndex (0,6,8),false,(105503/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1076,
    7,
    49,
    1080,
    1094,
    881],⟨areaIndex (2,6,8),false,(84921/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[1077,
    22,
    1075,
    65,
    1077],⟨areaIndex (0,7,9),false,(76577/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    60,
    67,
    1082,
    1112,
    1072,
    49],⟨areaIndex (1,2,6),true,(128589/1000000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (1,2,6),true,(128589/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(76577/125000)⟩,
    ⟨areaIndex (2,6,8),false,(84921/200000)⟩,
    ⟨areaIndex (0,6,8),false,(105503/200000)⟩,
    ⟨areaIndex (0,4,6),true,(6853/40000)⟩,
    ⟨areaIndex (5,7,9),false,(235723/500000)⟩,
    ⟨areaIndex (4,7,9),false,(204061/500000)⟩,
    ⟨areaIndex (3,7,9),true,(28499/200000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1076,
    1051,
    23,
    0,
    48,
    35,
    1045],⟨areaIndex (3,6,8),true,(36283/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1075,
    1051,
    23,
    1,
    22,
    38,
    1036],⟨areaIndex (4,6,9),true,(6593/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1065,
    13,
    1062,
    25,
    49,
    1045,
    9],⟨areaIndex (3,6,9),true,(134993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1047,
    1033,
    1042,
    1046,
    62,
    61,
    1101],⟨areaIndex (0,2,9),true,(196179/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1048,
    1034,
    1043,
    1047,
    1100,
    8,
    56],⟨areaIndex (0,6,9),true,(150381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1049,
    1035,
    1044,
    1048,
    61,
    59,
    1085],⟨areaIndex (0,7,9),true,(202901/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1050,
    1036,
    1045,
    1049,
    55,
    1071,
    52],⟨areaIndex (1,5,9),true,(38901/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1051,
    1037,
    1046,
    1050,
    43,
    1059,
    51],⟨areaIndex (2,5,9),true,(33127/200000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (2,5,9),true,(33127/200000)⟩,
    ⟨areaIndex (1,5,9),true,(38901/200000)⟩,
    ⟨areaIndex (0,7,9),true,(202901/500000)⟩,
    ⟨areaIndex (0,6,9),true,(150381/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(196179/500000)⟩,
    ⟨areaIndex (3,6,9),true,(134993/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(6593/62500)⟩,
    ⟨areaIndex (3,6,8),true,(36283/200000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def steps129 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1052,
    1038,
    1047,
    1051,
    24,
    1059,
    21],⟨areaIndex (2,6,9),true,(2117/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1053,
    1039,
    1048,
    1052,
    27,
    1047,
    50],⟨areaIndex (5,6,9),true,(9247/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1054,
    1040,
    1049,
    1053,
    37,
    1047,
    50],⟨areaIndex (5,7,9),true,(34699/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1055,
    1041,
    1050,
    1054,
    23,
    22,
    21],⟨areaIndex (6,7,9),true,(160323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1044,
    36,
    1042,
    41,
    1103,
    65,
    46],⟨areaIndex (0,5,9),true,(137969/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1109,
    45,
    29],⟨areaIndex (0,2,3),true,(312787/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    46,
    1065],⟨areaIndex (0,2,4),true,(378921/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[40,
    47,
    1065],⟨areaIndex (0,2,5),true,(378317/1000000)⟩⟩]
def state129 : List Endpoint := [⟨areaIndex (0,2,5),true,(378317/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(378921/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(312787/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(137969/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(160323/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(34699/200000)⟩,
    ⟨areaIndex (5,6,9),true,(9247/62500)⟩,
    ⟨areaIndex (2,6,9),true,(2117/20000)⟩] ++ state128
theorem checked129 : replayFast facts clauses state128 steps129 = some state129 := by decide +kernel

def steps130 : List Step := [.regular ⟨.polynomial 23,[1112,
    1099,
    28],⟨areaIndex (0,3,7),true,(326377/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[1094,
    47,
    1056],⟨areaIndex (0,3,8),true,(63803/200000)⟩⟩,
    .regular ⟨.polynomial 24,[22,
    1101,
    29],⟨areaIndex (0,4,7),true,(405297/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    1102,
    38],⟨areaIndex (0,5,7),true,(79227/200000)⟩⟩,
    .regular ⟨.polynomial 26,[1097,
    15,
    1044],⟨areaIndex (0,6,8),true,(336381/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1100,
    1098,
    15],⟨areaIndex (7,8,9),false,(186659/500000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    1080,
    13],⟨areaIndex (1,2,9),true,(327439/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[45,
    1092,
    41],⟨areaIndex (1,3,5),true,(46827/125000)⟩⟩]
def state130 : List Endpoint := [⟨areaIndex (1,3,5),true,(46827/125000)⟩,
    ⟨areaIndex (1,2,9),true,(327439/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(186659/500000)⟩,
    ⟨areaIndex (0,6,8),true,(336381/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(79227/200000)⟩,
    ⟨areaIndex (0,4,7),true,(405297/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(63803/200000)⟩,
    ⟨areaIndex (0,3,7),true,(326377/1000000)⟩] ++ state129
theorem checked130 : replayFast facts clauses state129 steps130 = some state130 := by decide +kernel

def steps131 : List Step := [.regular ⟨.polynomial 30,[1093,
    1083,
    23],⟨areaIndex (1,3,8),true,(73483/200000)⟩⟩,
    .regular ⟨.polynomial 31,[1094,
    1083,
    22],⟨areaIndex (1,3,9),true,(320993/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[1083,
    19,
    1052],⟨areaIndex (1,5,8),true,(76101/200000)⟩⟩,
    .regular ⟨.polynomial 60,[1087,
    1085,
    15],⟨areaIndex (1,7,9),true,(346323/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[59,
    20,
    1054],⟨areaIndex (2,5,8),true,(407729/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1059,
    27,
    1053],⟨areaIndex (4,6,8),true,(9109/31250)⟩⟩,
    .regular ⟨.polynomial 34,[1060,
    59,
    54],⟨areaIndex (4,7,8),true,(191587/500000)⟩⟩,
    .regular ⟨.polynomial 35,[1057,
    21,
    1055],⟨areaIndex (5,6,8),true,(5218/15625)⟩⟩]
def state131 : List Endpoint := [⟨areaIndex (5,6,8),true,(5218/15625)⟩,
    ⟨areaIndex (4,7,8),true,(191587/500000)⟩,
    ⟨areaIndex (4,6,8),true,(9109/31250)⟩,
    ⟨areaIndex (2,5,8),true,(407729/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(346323/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(76101/200000)⟩,
    ⟨areaIndex (1,3,9),true,(320993/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(73483/200000)⟩] ++ state130
theorem checked131 : replayFast facts clauses state130 steps131 = some state131 := by decide +kernel

def steps132 : List Step := [.regular ⟨.polynomial 36,[1058,
    21,
    56],⟨areaIndex (5,7,8),true,(432999/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1112,
    1116,
    12],⟨areaIndex (6,7,8),false,(442739/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    1091,
    1111,
    6,
    12],⟨areaIndex (0,1,9),true,(187367/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    1078,
    61,
    49,
    44],⟨areaIndex (2,4,9),true,(3819/31250)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    71,
    1133],⟨areaIndex (2,3,5),true,(92749/500000)⟩⟩,
    .regular ⟨.polynomial 10,[1135,
    1077,
    19,
    921,
    1116],⟨areaIndex (2,3,8),true,(153/1250)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    55,
    1136,
    1129,
    1139],⟨areaIndex (0,5,8),true,(7421/50000)⟩⟩,
    .regular ⟨.polynomial 62,[71,
    10,
    1137,
    1089,
    1138],⟨areaIndex (2,6,8),true,(3057/20000)⟩⟩]
def state132 : List Endpoint := [⟨areaIndex (2,6,8),true,(3057/20000)⟩,
    ⟨areaIndex (0,5,8),true,(7421/50000)⟩,
    ⟨areaIndex (2,3,8),true,(153/1250)⟩,
    ⟨areaIndex (2,3,5),true,(92749/500000)⟩,
    ⟨areaIndex (2,4,9),true,(3819/31250)⟩,
    ⟨areaIndex (0,1,9),true,(187367/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(442739/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(432999/1000000)⟩] ++ state131
theorem checked132 : replayFast facts clauses state131 steps132 = some state132 := by decide +kernel

def steps133 : List Step := [.regular ⟨.polynomial 12,[858,
    19,
    1138,
    1123,
    1119],⟨areaIndex (0,2,6),true,(114599/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[1139,
    1065,
    1118,
    1,
    44],⟨areaIndex (2,8,9),true,(29819/200000)⟩⟩,
    .regular ⟨.polynomial 40,[68,
    49,
    36,
    1085,
    48],⟨areaIndex (0,3,9),true,(2661/20000)⟩⟩,
    .regular ⟨.polynomial 40,[69,
    50,
    37,
    1086,
    52],⟨areaIndex (4,7,9),true,(123691/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    5,
    26,
    24,
    1123],⟨areaIndex (0,3,5),true,(200447/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[28,
    12,
    25,
    1085,
    1124],⟨areaIndex (3,5,7),true,(40857/200000)⟩⟩,
    .regular ⟨.polynomial 57,[33,
    2,
    40,
    1081,
    51],⟨areaIndex (0,4,9),true,(14531/125000)⟩⟩,
    .regular ⟨.polynomial 58,[1130,
    15,
    26,
    66,
    13],⟨areaIndex (0,5,6),true,(170753/1000000)⟩⟩]
def state133 : List Endpoint := [⟨areaIndex (0,5,6),true,(170753/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(14531/125000)⟩,
    ⟨areaIndex (3,5,7),true,(40857/200000)⟩,
    ⟨areaIndex (0,3,5),true,(200447/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(123691/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(2661/20000)⟩,
    ⟨areaIndex (2,8,9),true,(29819/200000)⟩,
    ⟨areaIndex (0,2,6),true,(114599/1000000)⟩] ++ state132
theorem checked133 : replayFast facts clauses state132 steps133 = some state133 := by decide +kernel

def steps134 : List Step := [.regular ⟨.polynomial 54,[48,
    18,
    1107,
    1099,
    50],⟨areaIndex (1,4,6),true,(27161/250000)⟩⟩,
    .regular ⟨.polynomial 55,[49,
    17,
    1108,
    1099,
    51],⟨areaIndex (1,5,6),true,(3797/31250)⟩⟩,
    .regular ⟨.polynomial 43,[24,
    1085,
    43,
    1093,
    58],⟨areaIndex (1,4,9),true,(3051/20000)⟩⟩,
    .regular ⟨.polynomial 44,[897,
    20,
    935,
    62,
    17],⟨areaIndex (2,4,7),true,(25463/200000)⟩⟩,
    .regular ⟨.polynomial 45,[1102,
    62,
    898,
    20,
    54],⟨areaIndex (5,6,7),true,(33107/250000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    21,
    52,
    0,
    19],⟨areaIndex (3,5,6),true,(160147/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    57] ⟨areaIndex (0,4,8),true,(7059/50000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    1109] ⟨areaIndex (2,3,6),true,(52597/500000)⟩]
def state134 : List Endpoint := [⟨areaIndex (2,3,6),true,(52597/500000)⟩,
    ⟨areaIndex (0,4,8),true,(7059/50000)⟩,
    ⟨areaIndex (3,5,6),true,(160147/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(33107/250000)⟩,
    ⟨areaIndex (2,4,7),true,(25463/200000)⟩,
    ⟨areaIndex (1,4,9),true,(3051/20000)⟩,
    ⟨areaIndex (1,5,6),true,(3797/31250)⟩,
    ⟨areaIndex (1,4,6),true,(27161/250000)⟩] ++ state133
theorem checked134 : replayFast facts clauses state133 steps134 = some state134 := by decide +kernel

def steps135 : List Step := [.support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [33,
    1056] ⟨areaIndex (1,2,3),true,(68347/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1162,
    1114,
    1134,
    22,
    43,
    0,
    19],⟨areaIndex (2,3,9),true,(147659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[1157,
    1108,
    10,
    17,
    1156,
    29],⟨areaIndex (2,6,8),true,(38213/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1158,
    1109,
    11,
    18,
    42,
    1114,
    13],⟨areaIndex (3,6,7),true,(7019/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1159,
    1110,
    12,
    19,
    41,
    8,
    1097],⟨areaIndex (4,6,7),true,(140993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1160,
    1111,
    13,
    20,
    1141,
    945,
    28],⟨areaIndex (6,7,8),true,(31451/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[65,
    1086,
    1139,
    57,
    1158,
    1155],⟨areaIndex (0,3,9),false,(439001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[66,
    1087,
    1140,
    58,
    18,
    9,
    1104],⟨areaIndex (3,5,9),false,(314251/1000000)⟩⟩]
def state135 : List Endpoint := [⟨areaIndex (3,5,9),false,(314251/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(439001/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(31451/125000)⟩,
    ⟨areaIndex (4,6,7),true,(140993/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(7019/50000)⟩,
    ⟨areaIndex (2,6,8),true,(38213/250000)⟩,
    ⟨areaIndex (2,3,9),true,(147659/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(68347/500000)⟩] ++ state134
theorem checked135 : replayFast facts clauses state134 steps135 = some state135 := by decide +kernel

def steps136 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[67,
    1088,
    1141,
    59,
    47,
    4,
    1104],⟨areaIndex (3,7,9),true,(4453/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[68,
    1089,
    1142,
    60,
    46,
    4,
    1097],⟨areaIndex (4,7,9),false,(12753/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[69,
    1090,
    1143,
    61,
    46,
    13,
    1093],⟨areaIndex (5,7,9),false,(471429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[70,
    1091,
    1144,
    62,
    1147,
    5],⟨areaIndex (7,8,9),true,(83253/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[1147,
    6,
    47,
    1151,
    49,
    13],⟨areaIndex (0,4,6),true,(8569/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1148,
    7,
    48,
    1152,
    1148],⟨areaIndex (0,6,8),false,(65939/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1149,
    8,
    49,
    1153,
    1167,
    954],⟨areaIndex (2,6,8),false,(424581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1147,
    1122,
    22,
    71,
    46,
    33,
    1116],⟨areaIndex (3,6,8),true,(90711/500000)⟩⟩]
def state136 : List Endpoint := [⟨areaIndex (3,6,8),true,(90711/500000)⟩,
    ⟨areaIndex (2,6,8),false,(424581/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(65939/125000)⟩,
    ⟨areaIndex (0,4,6),true,(8569/50000)⟩,
    ⟨areaIndex (7,8,9),true,(83253/500000)⟩,
    ⟨areaIndex (5,7,9),false,(471429/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(12753/31250)⟩,
    ⟨areaIndex (3,7,9),true,(4453/31250)⟩] ++ state135
theorem checked136 : replayFast facts clauses state135 steps136 = some state136 := by decide +kernel

def steps137 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1146,
    1122,
    22,
    72,
    21,
    36,
    1107],⟨areaIndex (4,6,9),true,(21099/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1136,
    12,
    1133,
    24,
    47,
    1116,
    8],⟨areaIndex (3,6,9),true,(135001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1118,
    1104,
    1113,
    1117,
    60,
    59,
    1172],⟨areaIndex (0,2,9),true,(196189/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1119,
    1105,
    1114,
    1118,
    1171,
    6,
    54],⟨areaIndex (0,6,9),true,(30079/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1120,
    1106,
    1115,
    1119,
    59,
    57,
    1156],⟨areaIndex (0,7,9),true,(16233/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1121,
    1107,
    1116,
    1120,
    53,
    1142,
    50],⟨areaIndex (1,5,9),true,(97259/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1122,
    1108,
    1117,
    1121,
    41,
    1130,
    49],⟨areaIndex (2,5,9),true,(4141/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1123,
    1109,
    1118,
    1122,
    23,
    1130,
    20],⟨areaIndex (2,6,9),true,(105851/1000000)⟩⟩]
def state137 : List Endpoint := [⟨areaIndex (2,6,9),true,(105851/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(4141/25000)⟩,
    ⟨areaIndex (1,5,9),true,(97259/500000)⟩,
    ⟨areaIndex (0,7,9),true,(16233/40000)⟩,
    ⟨areaIndex (0,6,9),true,(30079/200000)⟩,
    ⟨areaIndex (0,2,9),true,(196189/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135001/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21099/200000)⟩] ++ state136
theorem checked137 : replayFast facts clauses state136 steps137 = some state137 := by decide +kernel

def steps138 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1124,
    1110,
    1119,
    1123,
    26,
    1118,
    48],⟨areaIndex (5,6,9),true,(73979/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1125,
    1111,
    1120,
    1124,
    35,
    1118,
    48],⟨areaIndex (5,7,9),true,(173499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1126,
    1112,
    1121,
    1125,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(160329/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1115,
    15,
    1113,
    39,
    1174,
    63,
    44],⟨areaIndex (0,5,9),true,(68991/500000)⟩⟩,
    .regular ⟨.polynomial 20,[1180,
    43,
    28],⟨areaIndex (0,2,3),true,(312793/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[16,
    44,
    1136],⟨areaIndex (0,2,4),true,(378979/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[38,
    45,
    1136],⟨areaIndex (0,2,5),true,(23647/62500)⟩⟩,
    .regular ⟨.polynomial 23,[1183,
    1170,
    27],⟨areaIndex (0,3,7),true,(16319/50000)⟩⟩]
def state138 : List Endpoint := [⟨areaIndex (0,3,7),true,(16319/50000)⟩,
    ⟨areaIndex (0,2,5),true,(23647/62500)⟩,
    ⟨areaIndex (0,2,4),true,(378979/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(312793/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(68991/500000)⟩,
    ⟨areaIndex (6,7,9),true,(160329/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(173499/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(73979/500000)⟩] ++ state137
theorem checked138 : replayFast facts clauses state137 steps138 = some state138 := by decide +kernel

def steps139 : List Step := [.regular ⟨.polynomial 50,[1165,
    45,
    1127],⟨areaIndex (0,3,8),true,(6381/20000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    1172,
    28],⟨areaIndex (0,4,7),true,(405373/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    1173,
    37],⟨areaIndex (0,5,7),true,(396181/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1168,
    15,
    1115],⟨areaIndex (0,6,8),true,(67279/200000)⟩⟩,
    .regular ⟨.polynomial 59,[1171,
    1169,
    15],⟨areaIndex (7,8,9),false,(74659/200000)⟩⟩,
    .regular ⟨.polynomial 28,[93,
    1151,
    13],⟨areaIndex (1,2,9),true,(4093/12500)⟩⟩,
    .regular ⟨.polynomial 29,[44,
    1163,
    40],⟨areaIndex (1,3,5),true,(374651/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1164,
    1154,
    23],⟨areaIndex (1,3,8),true,(183711/500000)⟩⟩]
def state139 : List Endpoint := [⟨areaIndex (1,3,8),true,(183711/500000)⟩,
    ⟨areaIndex (1,3,5),true,(374651/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(4093/12500)⟩,
    ⟨areaIndex (7,8,9),false,(74659/200000)⟩,
    ⟨areaIndex (0,6,8),true,(67279/200000)⟩,
    ⟨areaIndex (0,5,7),true,(396181/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(405373/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(6381/20000)⟩] ++ state138
theorem checked139 : replayFast facts clauses state138 steps139 = some state139 := by decide +kernel

def steps140 : List Step := [.regular ⟨.polynomial 31,[1165,
    1154,
    22],⟨areaIndex (1,3,9),true,(321001/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[1154,
    19,
    1123],⟨areaIndex (1,5,8),true,(190259/500000)⟩⟩,
    .regular ⟨.polynomial 60,[1158,
    1156,
    15],⟨areaIndex (1,7,9),true,(346329/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[57,
    20,
    1125],⟨areaIndex (2,5,8),true,(81547/200000)⟩⟩,
    .regular ⟨.polynomial 51,[1130,
    27,
    1124],⟨areaIndex (4,6,8),true,(58299/200000)⟩⟩,
    .regular ⟨.polynomial 34,[1131,
    57,
    33],⟨areaIndex (4,7,8),true,(383197/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1128,
    21,
    1126],⟨areaIndex (5,6,8),true,(166979/500000)⟩⟩,
    .regular ⟨.polynomial 36,[1129,
    21,
    35],⟨areaIndex (5,7,8),true,(86601/200000)⟩⟩]
def state140 : List Endpoint := [⟨areaIndex (5,7,8),true,(86601/200000)⟩,
    ⟨areaIndex (5,6,8),true,(166979/500000)⟩,
    ⟨areaIndex (4,7,8),true,(383197/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(58299/200000)⟩,
    ⟨areaIndex (2,5,8),true,(81547/200000)⟩,
    ⟨areaIndex (1,7,9),true,(346329/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(190259/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321001/1000000)⟩] ++ state139
theorem checked140 : replayFast facts clauses state139 steps140 = some state140 := by decide +kernel

def steps141 : List Step := [.regular ⟨.polynomial 37,[1183,
    1187,
    12],⟨areaIndex (6,7,8),false,(17709/40000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    1162,
    1182,
    6,
    12],⟨areaIndex (0,1,9),true,(93693/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    1149,
    59,
    48,
    43],⟨areaIndex (2,4,9),true,(122223/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    69,
    1204],⟨areaIndex (2,3,5),true,(185511/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1206,
    1148,
    19,
    992,
    1187],⟨areaIndex (2,3,8),true,(24481/200000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    54,
    1207,
    1200,
    1210],⟨areaIndex (0,5,8),true,(148429/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[928,
    18,
    1208,
    1193,
    1189],⟨areaIndex (0,2,6),true,(114601/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[64,
    46,
    34,
    1154,
    45],⟨areaIndex (0,3,9),true,(133073/1000000)⟩⟩]
def state141 : List Endpoint := [⟨areaIndex (0,3,9),true,(133073/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114601/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(148429/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(24481/200000)⟩,
    ⟨areaIndex (2,3,5),true,(185511/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(122223/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(93693/500000)⟩,
    ⟨areaIndex (6,7,8),false,(17709/40000)⟩] ++ state140
theorem checked141 : replayFast facts clauses state140 steps141 = some state141 := by decide +kernel

def steps142 : List Step := [.regular ⟨.polynomial 40,[65,
    47,
    35,
    1155,
    49],⟨areaIndex (4,7,9),true,(15463/125000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    1192],⟨areaIndex (0,3,5),true,(200483/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    1154,
    1193],⟨areaIndex (3,5,7),true,(102147/500000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    1150,
    48],⟨areaIndex (0,4,9),true,(14533/125000)⟩⟩,
    .regular ⟨.polynomial 58,[1199,
    13,
    24,
    63,
    11],⟨areaIndex (0,5,6),true,(85387/500000)⟩⟩,
    .regular ⟨.polynomial 64,[1197,
    1141,
    1194,
    55,
    47],⟨areaIndex (7,8,9),true,(166507/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[118,
    17,
    1177,
    1169,
    47],⟨areaIndex (1,4,6),true,(108653/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[119,
    16,
    1178,
    1169,
    48],⟨areaIndex (1,5,6),true,(121513/1000000)⟩⟩]
def state142 : List Endpoint := [⟨areaIndex (1,5,6),true,(121513/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(108653/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166507/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(85387/500000)⟩,
    ⟨areaIndex (0,4,9),true,(14533/125000)⟩,
    ⟨areaIndex (3,5,7),true,(102147/500000)⟩,
    ⟨areaIndex (0,3,5),true,(200483/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(15463/125000)⟩] ++ state141
theorem checked142 : replayFast facts clauses state141 steps142 = some state142 := by decide +kernel

def steps143 : List Step := [.regular ⟨.polynomial 43,[23,
    1155,
    42,
    1163,
    56],⟨areaIndex (1,4,9),true,(152563/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[967,
    19,
    1005,
    60,
    16],⟨areaIndex (2,4,7),true,(12733/100000)⟩⟩,
    .regular ⟨.polynomial 45,[1172,
    60,
    968,
    19,
    51],⟨areaIndex (5,6,7),true,(132437/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[63,
    20,
    51,
    0,
    18],⟨areaIndex (3,5,6),true,(80081/500000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    54] ⟨areaIndex (0,4,8),true,(28237/200000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [65,
    1179] ⟨areaIndex (2,3,6),true,(26299/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1231,
    1183,
    1203,
    20,
    41,
    69,
    17],⟨areaIndex (2,3,9),true,(147663/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[1226,
    1177,
    10,
    16,
    1225,
    27],⟨areaIndex (2,6,8),true,(76427/500000)⟩⟩]
def state143 : List Endpoint := [⟨areaIndex (2,6,8),true,(76427/500000)⟩,
    ⟨areaIndex (2,3,9),true,(147663/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(26299/250000)⟩,
    ⟨areaIndex (0,4,8),true,(28237/200000)⟩,
    ⟨areaIndex (3,5,6),true,(80081/500000)⟩,
    ⟨areaIndex (5,6,7),true,(132437/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(12733/100000)⟩,
    ⟨areaIndex (1,4,9),true,(152563/1000000)⟩] ++ state142
theorem checked143 : replayFast facts clauses state142 steps143 = some state143 := by decide +kernel

def steps144 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1227,
    1178,
    11,
    17,
    40,
    1183,
    13],⟨areaIndex (3,6,7),true,(70191/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1228,
    1179,
    12,
    18,
    39,
    7,
    1166],⟨areaIndex (4,6,7),true,(8813/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1229,
    1180,
    13,
    19,
    1210,
    1014,
    26],⟨areaIndex (6,7,8),true,(251609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[61,
    1155,
    1208,
    55,
    1227,
    1224],⟨areaIndex (0,3,9),false,(438999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[62,
    1156,
    1209,
    56,
    1230,
    4],⟨areaIndex (2,8,9),true,(149097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[63,
    1157,
    1210,
    57,
    19,
    9,
    1174],⟨areaIndex (3,5,9),false,(314241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[64,
    1158,
    1211,
    58,
    46,
    5,
    1174],⟨areaIndex (3,7,9),true,(71249/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[65,
    1159,
    1212,
    59,
    45,
    5,
    1167],⟨areaIndex (4,7,9),false,(204039/500000)⟩⟩]
def state144 : List Endpoint := [⟨areaIndex (4,7,9),false,(204039/500000)⟩,
    ⟨areaIndex (3,7,9),true,(71249/500000)⟩,
    ⟨areaIndex (3,5,9),false,(314241/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(149097/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(438999/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(251609/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(8813/62500)⟩,
    ⟨areaIndex (3,6,7),true,(70191/500000)⟩] ++ state143
theorem checked144 : replayFast facts clauses state143 steps144 = some state144 := by decide +kernel

def steps145 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[66,
    1160,
    1213,
    60,
    45,
    13,
    1163],⟨areaIndex (5,7,9),false,(471417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[1216,
    6,
    45,
    1220,
    47,
    12],⟨areaIndex (0,4,6),true,(21427/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1217,
    7,
    46,
    1221,
    1217],⟨areaIndex (0,6,8),false,(527511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1218,
    8,
    47,
    1222,
    1236,
    1023],⟨areaIndex (2,6,8),false,(424563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[1219,
    22,
    1217,
    63,
    1219],⟨areaIndex (0,7,9),false,(612613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    58,
    65,
    1224,
    1254,
    1214,
    47],⟨areaIndex (1,2,6),true,(12859/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1218,
    1193,
    23,
    0,
    46,
    33,
    1187],⟨areaIndex (3,6,8),true,(181427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1217,
    1193,
    23,
    1,
    22,
    36,
    1178],⟨areaIndex (4,6,9),true,(105499/1000000)⟩⟩]
def state145 : List Endpoint := [⟨areaIndex (4,6,9),true,(105499/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(181427/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(12859/100000)⟩,
    ⟨areaIndex (0,7,9),false,(612613/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(424563/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(527511/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21427/125000)⟩,
    ⟨areaIndex (5,7,9),false,(471417/1000000)⟩] ++ state144
theorem checked145 : replayFast facts clauses state144 steps145 = some state145 := by decide +kernel

def steps146 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1207,
    14,
    1204,
    25,
    47,
    1187,
    9],⟨areaIndex (3,6,9),true,(135007/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1189,
    1175,
    1184,
    1188,
    60,
    59,
    1243],⟨areaIndex (0,2,9),true,(49049/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1190,
    1176,
    1185,
    1189,
    1242,
    8,
    54],⟨areaIndex (0,6,9),true,(37601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1191,
    1177,
    1186,
    1190,
    59,
    57,
    1227],⟨areaIndex (0,7,9),true,(5073/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1192,
    1178,
    1187,
    1191,
    53,
    1213,
    50],⟨areaIndex (1,5,9),true,(194527/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1193,
    1179,
    1188,
    1192,
    41,
    1201,
    49],⟨areaIndex (2,5,9),true,(165643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1194,
    1180,
    1189,
    1193,
    24,
    1201,
    22],⟨areaIndex (2,6,9),true,(26463/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1195,
    1181,
    1190,
    1194,
    27,
    1189,
    48],⟨areaIndex (5,6,9),true,(147961/1000000)⟩⟩]
def state146 : List Endpoint := [⟨areaIndex (5,6,9),true,(147961/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(26463/250000)⟩,
    ⟨areaIndex (2,5,9),true,(165643/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(194527/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(5073/12500)⟩,
    ⟨areaIndex (0,6,9),true,(37601/250000)⟩,
    ⟨areaIndex (0,2,9),true,(49049/125000)⟩,
    ⟨areaIndex (3,6,9),true,(135007/1000000)⟩] ++ state145
theorem checked146 : replayFast facts clauses state145 steps146 = some state146 := by decide +kernel

def steps147 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1196,
    1182,
    1191,
    1195,
    37,
    1189,
    48],⟨areaIndex (5,7,9),true,(173501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1197,
    1183,
    1192,
    1196,
    24,
    23,
    22],⟨areaIndex (6,7,9),true,(80167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1186,
    36,
    1184,
    41,
    1245,
    63,
    44],⟨areaIndex (0,5,9),true,(137989/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1251,
    44,
    29],⟨areaIndex (0,2,3),true,(312797/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[18,
    45,
    1207],⟨areaIndex (0,2,4),true,(379017/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[40,
    46,
    1207],⟨areaIndex (0,2,5),true,(3027/8000)⟩⟩,
    .regular ⟨.polynomial 23,[1254,
    1241,
    29],⟨areaIndex (0,3,7),true,(163191/500000)⟩⟩,
    .regular ⟨.polynomial 50,[1236,
    47,
    1198],⟨areaIndex (0,3,8),true,(319073/1000000)⟩⟩]
def state147 : List Endpoint := [⟨areaIndex (0,3,8),true,(319073/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(163191/500000)⟩,
    ⟨areaIndex (0,2,5),true,(3027/8000)⟩,
    ⟨areaIndex (0,2,4),true,(379017/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(312797/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(137989/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80167/500000)⟩,
    ⟨areaIndex (5,7,9),true,(173501/1000000)⟩] ++ state146
theorem checked147 : replayFast facts clauses state146 steps147 = some state147 := by decide +kernel

def steps148 : List Step := [.regular ⟨.polynomial 24,[22,
    1243,
    30],⟨areaIndex (0,4,7),true,(25339/62500)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    1244,
    38],⟨areaIndex (0,5,7),true,(396211/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1239,
    15,
    1186],⟨areaIndex (0,6,8),true,(84101/250000)⟩⟩,
    .regular ⟨.polynomial 59,[1242,
    1240,
    15],⟨areaIndex (7,8,9),false,(2333/6250)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    1222,
    13],⟨areaIndex (1,2,9),true,(163721/500000)⟩⟩,
    .regular ⟨.polynomial 29,[45,
    1234,
    41],⟨areaIndex (1,3,5),true,(14987/40000)⟩⟩,
    .regular ⟨.polynomial 30,[1235,
    1225,
    23],⟨areaIndex (1,3,8),true,(367427/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[1236,
    1225,
    22],⟨areaIndex (1,3,9),true,(321007/1000000)⟩⟩]
def state148 : List Endpoint := [⟨areaIndex (1,3,9),true,(321007/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(367427/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(14987/40000)⟩,
    ⟨areaIndex (1,2,9),true,(163721/500000)⟩,
    ⟨areaIndex (7,8,9),false,(2333/6250)⟩,
    ⟨areaIndex (0,6,8),true,(84101/250000)⟩,
    ⟨areaIndex (0,5,7),true,(396211/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(25339/62500)⟩] ++ state147
theorem checked148 : replayFast facts clauses state147 steps148 = some state148 := by decide +kernel

def steps149 : List Step := [.regular ⟨.polynomial 32,[1225,
    19,
    1194],⟨areaIndex (1,5,8),true,(380527/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1229,
    1227,
    15],⟨areaIndex (1,7,9),true,(173167/500000)⟩⟩,
    .regular ⟨.polynomial 33,[37,
    20,
    1196],⟨areaIndex (2,5,8),true,(20387/50000)⟩⟩,
    .regular ⟨.polynomial 51,[1201,
    27,
    1195],⟨areaIndex (4,6,8),true,(291499/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[1202,
    59,
    54],⟨areaIndex (4,7,8),true,(383211/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1199,
    21,
    1197],⟨areaIndex (5,6,8),true,(333961/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1200,
    21,
    56],⟨areaIndex (5,7,8),true,(27063/62500)⟩⟩,
    .regular ⟨.polynomial 37,[1254,
    1258,
    12],⟨areaIndex (6,7,8),false,(110679/250000)⟩⟩]
def state149 : List Endpoint := [⟨areaIndex (6,7,8),false,(110679/250000)⟩,
    ⟨areaIndex (5,7,8),true,(27063/62500)⟩,
    ⟨areaIndex (5,6,8),true,(333961/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(383211/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(291499/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(20387/50000)⟩,
    ⟨areaIndex (1,7,9),true,(173167/500000)⟩,
    ⟨areaIndex (1,5,8),true,(380527/1000000)⟩] ++ state148
theorem checked149 : replayFast facts clauses state148 steps149 = some state149 := by decide +kernel

def steps150 : List Step := [.regular ⟨.polynomial 61,[28,
    1233,
    1253,
    6,
    12],⟨areaIndex (0,1,9),true,(93699/500000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    1220,
    61,
    50,
    45],⟨areaIndex (2,4,9),true,(122233/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    69,
    1275],⟨areaIndex (2,3,5),true,(185519/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1277,
    1219,
    19,
    1063,
    1258],⟨areaIndex (2,3,8),true,(122409/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    55,
    1278,
    1271,
    1281],⟨areaIndex (0,5,8),true,(37109/250000)⟩⟩,
    .regular ⟨.polynomial 12,[999,
    18,
    1279,
    1264,
    1260],⟨areaIndex (0,2,6),true,(57301/500000)⟩⟩,
    .regular ⟨.polynomial 40,[66,
    47,
    34,
    1225,
    46],⟨areaIndex (0,3,9),true,(4159/31250)⟩⟩,
    .regular ⟨.polynomial 40,[67,
    48,
    35,
    1226,
    51],⟨areaIndex (4,7,9),true,(61857/500000)⟩⟩]
def state150 : List Endpoint := [⟨areaIndex (4,7,9),true,(61857/500000)⟩,
    ⟨areaIndex (0,3,9),true,(4159/31250)⟩,
    ⟨areaIndex (0,2,6),true,(57301/500000)⟩,
    ⟨areaIndex (0,5,8),true,(37109/250000)⟩,
    ⟨areaIndex (2,3,8),true,(122409/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(185519/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(122233/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(93699/500000)⟩] ++ state149
theorem checked150 : replayFast facts clauses state149 steps150 = some state150 := by decide +kernel

def steps151 : List Step := [.regular ⟨.polynomial 14,[25,
    3,
    24,
    22,
    1263],⟨areaIndex (0,3,5),true,(50127/250000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    10,
    23,
    1225,
    1264],⟨areaIndex (3,5,7),true,(204299/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[31,
    2,
    38,
    1221,
    49],⟨areaIndex (0,4,9),true,(4651/40000)⟩⟩,
    .regular ⟨.polynomial 65,[26,
    24,
    62,
    1270,
    1266],⟨areaIndex (0,4,6),true,(2143/12500)⟩⟩,
    .regular ⟨.polynomial 58,[1271,
    14,
    25,
    65,
    12],⟨areaIndex (0,5,6),true,(42697/250000)⟩⟩,
    .regular ⟨.polynomial 54,[47,
    17,
    1248,
    1240,
    49],⟨areaIndex (1,4,6),true,(108659/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[48,
    16,
    1249,
    1240,
    50],⟨areaIndex (1,5,6),true,(1519/12500)⟩⟩,
    .regular ⟨.polynomial 43,[23,
    1226,
    42,
    1234,
    57],⟨areaIndex (1,4,9),true,(38143/250000)⟩⟩]
def state151 : List Endpoint := [⟨areaIndex (1,4,9),true,(38143/250000)⟩,
    ⟨areaIndex (1,5,6),true,(1519/12500)⟩,
    ⟨areaIndex (1,4,6),true,(108659/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(42697/250000)⟩,
    ⟨areaIndex (0,4,6),true,(2143/12500)⟩,
    ⟨areaIndex (0,4,9),true,(4651/40000)⟩,
    ⟨areaIndex (3,5,7),true,(204299/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(50127/250000)⟩] ++ state150
theorem checked151 : replayFast facts clauses state150 steps151 = some state151 := by decide +kernel

def steps152 : List Step := [.regular ⟨.polynomial 44,[1038,
    19,
    1076,
    62,
    16],⟨areaIndex (2,4,7),true,(6367/50000)⟩⟩,
    .regular ⟨.polynomial 45,[1243,
    62,
    1039,
    19,
    53],⟨areaIndex (5,6,7),true,(33111/250000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    20,
    51,
    0,
    18],⟨areaIndex (3,5,6),true,(40043/250000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    56] ⟨areaIndex (0,4,8),true,(141187/1000000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [67,
    1250] ⟨areaIndex (2,3,6),true,(52599/500000)⟩,
    .support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    1197] ⟨areaIndex (1,2,3),true,(27339/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1303,
    1255,
    1275,
    21,
    42,
    0,
    18],⟨areaIndex (2,3,9),true,(147667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[1298,
    1249,
    10,
    17,
    1297,
    28],⟨areaIndex (2,6,8),true,(19107/125000)⟩⟩]
def state152 : List Endpoint := [⟨areaIndex (2,6,8),true,(19107/125000)⟩,
    ⟨areaIndex (2,3,9),true,(147667/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(27339/200000)⟩,
    ⟨areaIndex (2,3,6),true,(52599/500000)⟩,
    ⟨areaIndex (0,4,8),true,(141187/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(40043/250000)⟩,
    ⟨areaIndex (5,6,7),true,(33111/250000)⟩,
    ⟨areaIndex (2,4,7),true,(6367/50000)⟩] ++ state151
theorem checked152 : replayFast facts clauses state151 steps152 = some state152 := by decide +kernel

def steps153 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1299,
    1250,
    11,
    18,
    41,
    1255,
    14],⟨areaIndex (3,6,7),true,(4387/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1300,
    1251,
    12,
    19,
    40,
    8,
    1238],⟨areaIndex (4,6,7),true,(141017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1301,
    1252,
    13,
    20,
    1282,
    1086,
    27],⟨areaIndex (6,7,8),true,(25161/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[64,
    1227,
    1280,
    56,
    18,
    8,
    1244],⟨areaIndex (3,5,9),false,(157117/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[65,
    1228,
    1281,
    57,
    43,
    2,
    1236],⟨areaIndex (4,7,9),false,(204033/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[66,
    1229,
    1282,
    58,
    43,
    11,
    1232],⟨areaIndex (5,7,9),false,(47141/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1285,
    3,
    43,
    1289,
    1285],⟨areaIndex (0,6,8),false,(52751/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1286,
    4,
    44,
    1290,
    1304,
    1091],⟨areaIndex (2,6,8),false,(53069/125000)⟩⟩]
def state153 : List Endpoint := [⟨areaIndex (2,6,8),false,(53069/125000)⟩,
    ⟨areaIndex (0,6,8),false,(52751/100000)⟩,
    ⟨areaIndex (5,7,9),false,(47141/100000)⟩,
    ⟨areaIndex (4,7,9),false,(204033/500000)⟩,
    ⟨areaIndex (3,5,9),false,(157117/500000)⟩,
    ⟨areaIndex (6,7,8),true,(25161/100000)⟩,
    ⟨areaIndex (4,6,7),true,(141017/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(4387/31250)⟩] ++ state152
theorem checked153 : replayFast facts clauses state152 steps153 = some state153 := by decide +kernel

def steps154 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1284,
    1259,
    18,
    66,
    41,
    28,
    1253],⟨areaIndex (3,6,8),true,(18143/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1283,
    1259,
    18,
    67,
    17,
    31,
    1244],⟨areaIndex (4,6,9),true,(52751/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1273,
    8,
    1270,
    20,
    42,
    1253,
    75],⟨areaIndex (3,6,9),true,(135011/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1255,
    1241,
    1250,
    1254,
    55,
    54,
    1309],⟨areaIndex (0,2,9),true,(196201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1256,
    1242,
    1251,
    1255,
    1308,
    24,
    49],⟨areaIndex (0,6,9),true,(150409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1257,
    1243,
    1252,
    1256,
    54,
    52,
    1293],⟨areaIndex (0,7,9),true,(405851/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1258,
    1244,
    1253,
    1257,
    48,
    1279,
    45],⟨areaIndex (1,5,9),true,(194533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1259,
    1245,
    1254,
    1258,
    36,
    1267,
    44],⟨areaIndex (2,5,9),true,(82823/500000)⟩⟩]
def state154 : List Endpoint := [⟨areaIndex (2,5,9),true,(82823/500000)⟩,
    ⟨areaIndex (1,5,9),true,(194533/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(405851/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(150409/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(196201/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135011/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(52751/500000)⟩,
    ⟨areaIndex (3,6,8),true,(18143/100000)⟩] ++ state153
theorem checked154 : replayFast facts clauses state153 steps154 = some state154 := by decide +kernel

def steps155 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1260,
    1246,
    1255,
    1259,
    21,
    1254,
    42],⟨areaIndex (5,6,9),true,(36991/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1261,
    1247,
    1256,
    1260,
    31,
    1254,
    42],⟨areaIndex (5,7,9),true,(173503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1262,
    1248,
    1257,
    1261,
    17,
    16,
    15],⟨areaIndex (6,7,9),true,(160337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1251,
    101,
    1249,
    35,
    1310,
    57,
    38],⟨areaIndex (0,5,9),true,(27599/200000)⟩⟩,
    .regular ⟨.polynomial 20,[1316,
    38,
    23],⟨areaIndex (0,2,3),true,(391/1250)⟩⟩,
    .regular ⟨.polynomial 21,[33,
    39,
    1272],⟨areaIndex (0,2,4),true,(189521/500000)⟩⟩,
    .regular ⟨.polynomial 22,[33,
    40,
    1272],⟨areaIndex (0,2,5),true,(37839/100000)⟩⟩,
    .regular ⟨.polynomial 23,[1319,
    1306,
    22],⟨areaIndex (0,3,7),true,(20399/62500)⟩⟩]
def state155 : List Endpoint := [⟨areaIndex (0,3,7),true,(20399/62500)⟩,
    ⟨areaIndex (0,2,5),true,(37839/100000)⟩,
    ⟨areaIndex (0,2,4),true,(189521/500000)⟩,
    ⟨areaIndex (0,2,3),true,(391/1250)⟩,
    ⟨areaIndex (0,5,9),true,(27599/200000)⟩,
    ⟨areaIndex (6,7,9),true,(160337/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(173503/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(36991/250000)⟩] ++ state154
theorem checked155 : replayFast facts clauses state154 steps155 = some state155 := by decide +kernel

def steps156 : List Step := [.regular ⟨.polynomial 50,[1301,
    41,
    1263],⟨areaIndex (0,3,8),true,(19943/62500)⟩⟩,
    .regular ⟨.polynomial 24,[37,
    1308,
    23],⟨areaIndex (0,4,7),true,(405457/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[37,
    1309,
    32],⟨areaIndex (0,5,7),true,(49529/125000)⟩⟩,
    .regular ⟨.polynomial 26,[1304,
    14,
    1251],⟨areaIndex (0,6,8),true,(336409/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1307,
    1305,
    14],⟨areaIndex (7,8,9),false,(373269/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[38,
    1298,
    34],⟨areaIndex (1,3,5),true,(93673/250000)⟩⟩,
    .regular ⟨.polynomial 30,[1299,
    1289,
    21],⟨areaIndex (1,3,8),true,(36743/100000)⟩⟩,
    .regular ⟨.polynomial 31,[1300,
    1289,
    20],⟨areaIndex (1,3,9),true,(321011/1000000)⟩⟩]
def state156 : List Endpoint := [⟨areaIndex (1,3,9),true,(321011/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(36743/100000)⟩,
    ⟨areaIndex (1,3,5),true,(93673/250000)⟩,
    ⟨areaIndex (7,8,9),false,(373269/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(336409/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(49529/125000)⟩,
    ⟨areaIndex (0,4,7),true,(405457/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(19943/62500)⟩] ++ state155
theorem checked156 : replayFast facts clauses state155 steps156 = some state156 := by decide +kernel

def steps157 : List Step := [.regular ⟨.polynomial 32,[1289,
    17,
    1258],⟨areaIndex (1,5,8),true,(380533/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1293,
    1291,
    14],⟨areaIndex (1,7,9),true,(346337/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[101,
    18,
    1260],⟨areaIndex (2,5,8),true,(407743/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1265,
    25,
    1259],⟨areaIndex (4,6,8),true,(145751/500000)⟩⟩,
    .regular ⟨.polynomial 34,[1266,
    52,
    118],⟨areaIndex (4,7,8),true,(383221/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1263,
    20,
    1261],⟨areaIndex (5,6,8),true,(83491/250000)⟩⟩,
    .regular ⟨.polynomial 36,[1264,
    20,
    120],⟨areaIndex (5,7,8),true,(43301/100000)⟩⟩,
    .regular ⟨.polynomial 37,[1318,
    1322,
    11],⟨areaIndex (6,7,8),false,(442711/1000000)⟩⟩]
def state157 : List Endpoint := [⟨areaIndex (6,7,8),false,(442711/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(43301/100000)⟩,
    ⟨areaIndex (5,6,8),true,(83491/250000)⟩,
    ⟨areaIndex (4,7,8),true,(383221/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(145751/500000)⟩,
    ⟨areaIndex (2,5,8),true,(407743/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(346337/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(380533/1000000)⟩] ++ state156
theorem checked157 : replayFast facts clauses state156 steps157 = some state157 := by decide +kernel

def steps158 : List Step := [.regular ⟨.polynomial 61,[26,
    1297,
    1317,
    6,
    11],⟨areaIndex (0,1,9),true,(187407/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[29,
    1284,
    54,
    42,
    109],⟨areaIndex (2,4,9),true,(382/3125)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    7,
    19,
    62,
    1339],⟨areaIndex (2,3,5),true,(7421/40000)⟩⟩,
    .regular ⟨.polynomial 10,[1341,
    1283,
    18,
    1127,
    1322],⟨areaIndex (2,3,8),true,(122411/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[21,
    48,
    1342,
    1335,
    1345],⟨areaIndex (0,5,8),true,(148439/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[58,
    110,
    31,
    1288,
    40],⟨areaIndex (0,3,9),true,(66549/500000)⟩⟩,
    .regular ⟨.polynomial 40,[59,
    111,
    32,
    1289,
    114],⟨areaIndex (4,7,9),true,(3093/25000)⟩⟩,
    .regular ⟨.polynomial 14,[23,
    2,
    22,
    20,
    1326],⟨areaIndex (0,3,5),true,(50131/250000)⟩⟩]
def state158 : List Endpoint := [⟨areaIndex (0,3,5),true,(50131/250000)⟩,
    ⟨areaIndex (4,7,9),true,(3093/25000)⟩,
    ⟨areaIndex (0,3,9),true,(66549/500000)⟩,
    ⟨areaIndex (0,5,8),true,(148439/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122411/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(7421/40000)⟩,
    ⟨areaIndex (2,4,9),true,(382/3125)⟩,
    ⟨areaIndex (0,1,9),true,(187407/1000000)⟩] ++ state157
theorem checked158 : replayFast facts clauses state157 steps158 = some state158 := by decide +kernel

def steps159 : List Step := [.regular ⟨.polynomial 41,[24,
    9,
    21,
    1288,
    1327],⟨areaIndex (3,5,7),true,(204303/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[29,
    2,
    35,
    1284,
    43],⟨areaIndex (0,4,9),true,(58141/500000)⟩⟩,
    .regular ⟨.polynomial 65,[24,
    22,
    54,
    1333,
    1329],⟨areaIndex (0,4,6),true,(34291/200000)⟩⟩,
    .regular ⟨.polynomial 58,[1334,
    13,
    23,
    57,
    11],⟨areaIndex (0,5,6),true,(170797/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[1332,
    1276,
    1329,
    49,
    45],⟨areaIndex (7,8,9),true,(41627/250000)⟩⟩,
    .regular ⟨.polynomial 54,[111,
    17,
    1312,
    1304,
    45],⟨areaIndex (1,4,6),true,(108663/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[112,
    16,
    1313,
    1304,
    46],⟨areaIndex (1,5,6),true,(30381/250000)⟩⟩,
    .regular ⟨.polynomial 43,[23,
    1290,
    40,
    1298,
    51],⟨areaIndex (1,4,9),true,(152579/1000000)⟩⟩]
def state159 : List Endpoint := [⟨areaIndex (1,4,9),true,(152579/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(30381/250000)⟩,
    ⟨areaIndex (1,4,6),true,(108663/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(41627/250000)⟩,
    ⟨areaIndex (0,5,6),true,(170797/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34291/200000)⟩,
    ⟨areaIndex (0,4,9),true,(58141/500000)⟩,
    ⟨areaIndex (3,5,7),true,(204303/1000000)⟩] ++ state158
theorem checked159 : replayFast facts clauses state158 steps159 = some state159 := by decide +kernel

def steps160 : List Step := [.regular ⟨.polynomial 44,[1102,
    19,
    1140,
    54,
    16],⟨areaIndex (2,4,7),true,(127347/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1307,
    54,
    1103,
    19,
    49],⟨areaIndex (5,6,7),true,(4139/31250)⟩⟩,
    .regular ⟨.polynomial 56,[57,
    20,
    49,
    0,
    18],⟨areaIndex (3,5,6),true,(160179/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    52] ⟨areaIndex (0,4,8),true,(35297/250000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    1314] ⟨areaIndex (2,3,6),true,(105199/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1366,
    1318,
    1338,
    20,
    40,
    63,
    17],⟨areaIndex (2,3,9),true,(147669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1361,
    1312,
    10,
    80,
    38,
    1317,
    13],⟨areaIndex (3,6,7),true,(28077/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1362,
    1313,
    11,
    81,
    37,
    6,
    1300],⟨areaIndex (4,6,7),true,(141023/1000000)⟩⟩]
def state160 : List Endpoint := [⟨areaIndex (4,6,7),true,(141023/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(28077/200000)⟩,
    ⟨areaIndex (2,3,9),true,(147669/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105199/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(35297/250000)⟩,
    ⟨areaIndex (3,5,6),true,(160179/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(4139/31250)⟩,
    ⟨areaIndex (2,4,7),true,(127347/1000000)⟩] ++ state159
theorem checked160 : replayFast facts clauses state159 steps160 = some state160 := by decide +kernel

def steps161 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1363,
    1314,
    12,
    82,
    1344,
    1148,
    25],⟨areaIndex (6,7,8),true,(251611/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[58,
    1289,
    1342,
    52,
    1361,
    1358],⟨areaIndex (0,3,9),false,(219499/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[59,
    1290,
    1343,
    53,
    18,
    7,
    1307],⟨areaIndex (3,5,9),false,(314229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[60,
    1291,
    1344,
    54,
    43,
    4,
    1307],⟨areaIndex (3,7,9),true,(142499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[61,
    1292,
    1345,
    55,
    42,
    4,
    1300],⟨areaIndex (4,7,9),false,(408059/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    1293,
    1346,
    56,
    42,
    11,
    1296],⟨areaIndex (5,7,9),false,(94281/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1349,
    5,
    42,
    1353,
    1349],⟨areaIndex (0,6,8),false,(527509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1350,
    6,
    43,
    1354,
    1368,
    1155],⟨areaIndex (2,6,8),false,(212273/500000)⟩⟩]
def state161 : List Endpoint := [⟨areaIndex (2,6,8),false,(212273/500000)⟩,
    ⟨areaIndex (0,6,8),false,(527509/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(94281/200000)⟩,
    ⟨areaIndex (4,7,9),false,(408059/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(142499/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(314229/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(219499/500000)⟩,
    ⟨areaIndex (6,7,8),true,(251611/1000000)⟩] ++ state160
theorem checked161 : replayFast facts clauses state160 steps161 = some state161 := by decide +kernel

def steps162 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1348,
    1323,
    18,
    130,
    41,
    28,
    1317],⟨areaIndex (3,6,8),true,(22679/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1347,
    1323,
    18,
    131,
    17,
    31,
    1308],⟨areaIndex (4,6,9),true,(21101/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1337,
    10,
    1334,
    20,
    42,
    1317,
    6],⟨areaIndex (3,6,9),true,(135013/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1319,
    1305,
    1314,
    1318,
    54,
    53,
    1373],⟨areaIndex (0,2,9),true,(49051/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1320,
    1306,
    1315,
    1319,
    1372,
    25,
    48],⟨areaIndex (0,6,9),true,(150413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1321,
    1307,
    1316,
    1320,
    53,
    51,
    1357],⟨areaIndex (0,7,9),true,(202929/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1322,
    1308,
    1317,
    1321,
    48,
    1343,
    45],⟨areaIndex (1,5,9),true,(194537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1323,
    1309,
    1318,
    1322,
    36,
    1331,
    44],⟨areaIndex (2,5,9),true,(165647/1000000)⟩⟩]
def state162 : List Endpoint := [⟨areaIndex (2,5,9),true,(165647/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(194537/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(202929/500000)⟩,
    ⟨areaIndex (0,6,9),true,(150413/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(49051/125000)⟩,
    ⟨areaIndex (3,6,9),true,(135013/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21101/200000)⟩,
    ⟨areaIndex (3,6,8),true,(22679/125000)⟩] ++ state161
theorem checked162 : replayFast facts clauses state161 steps162 = some state162 := by decide +kernel

def steps163 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1324,
    1310,
    1319,
    1323,
    19,
    1331,
    80],⟨areaIndex (2,6,9),true,(105853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1325,
    1311,
    1320,
    1324,
    22,
    1319,
    43],⟨areaIndex (5,6,9),true,(29593/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1326,
    1312,
    1321,
    1325,
    33,
    1319,
    43],⟨areaIndex (5,7,9),true,(2711/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1327,
    1313,
    1322,
    1326,
    20,
    19,
    18],⟨areaIndex (6,7,9),true,(160339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1316,
    31,
    1314,
    37,
    1375,
    57,
    39],⟨areaIndex (0,5,9),true,(68999/500000)⟩⟩,
    .regular ⟨.polynomial 20,[1381,
    103,
    24],⟨areaIndex (0,2,3),true,(312801/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[35,
    104,
    1337],⟨areaIndex (0,2,4),true,(379057/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[35,
    105,
    1337],⟨areaIndex (0,2,5),true,(378399/1000000)⟩⟩]
def state163 : List Endpoint := [⟨areaIndex (0,2,5),true,(378399/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(379057/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(312801/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(68999/500000)⟩,
    ⟨areaIndex (6,7,9),true,(160339/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(2711/15625)⟩,
    ⟨areaIndex (5,6,9),true,(29593/200000)⟩,
    ⟨areaIndex (2,6,9),true,(105853/1000000)⟩] ++ state162
theorem checked163 : replayFast facts clauses state162 steps163 = some state163 := by decide +kernel

def steps164 : List Step := [.regular ⟨.polynomial 23,[1384,
    1371,
    25],⟨areaIndex (0,3,7),true,(65277/200000)⟩⟩,
    .regular ⟨.polynomial 50,[1366,
    43,
    1328],⟨areaIndex (0,3,8),true,(159549/500000)⟩⟩,
    .regular ⟨.polynomial 24,[39,
    1373,
    26],⟨areaIndex (0,4,7),true,(202739/500000)⟩⟩,
    .regular ⟨.polynomial 25,[39,
    1374,
    33],⟨areaIndex (0,5,7),true,(79249/200000)⟩⟩,
    .regular ⟨.polynomial 26,[1369,
    15,
    1316],⟨areaIndex (0,6,8),true,(336413/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1372,
    1370,
    15],⟨areaIndex (7,8,9),false,(186631/500000)⟩⟩,
    .regular ⟨.polynomial 28,[152,
    1352,
    13],⟨areaIndex (1,2,9),true,(327443/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[40,
    1364,
    36],⟨areaIndex (1,3,5),true,(374703/1000000)⟩⟩]
def state164 : List Endpoint := [⟨areaIndex (1,3,5),true,(374703/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(327443/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(186631/500000)⟩,
    ⟨areaIndex (0,6,8),true,(336413/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(79249/200000)⟩,
    ⟨areaIndex (0,4,7),true,(202739/500000)⟩,
    ⟨areaIndex (0,3,8),true,(159549/500000)⟩,
    ⟨areaIndex (0,3,7),true,(65277/200000)⟩] ++ state163
theorem checked164 : replayFast facts clauses state163 steps164 = some state164 := by decide +kernel

def steps165 : List Step := [.regular ⟨.polynomial 30,[1365,
    1355,
    23],⟨areaIndex (1,3,8),true,(45929/125000)⟩⟩,
    .regular ⟨.polynomial 31,[1366,
    1355,
    22],⟨areaIndex (1,3,9),true,(321013/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[1355,
    19,
    1324],⟨areaIndex (1,5,8),true,(380537/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1359,
    1357,
    15],⟨areaIndex (1,7,9),true,(346339/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[167,
    20,
    1326],⟨areaIndex (2,5,8),true,(6371/15625)⟩⟩,
    .regular ⟨.polynomial 51,[1331,
    27,
    1325],⟨areaIndex (4,6,8),true,(58301/200000)⟩⟩,
    .regular ⟨.polynomial 34,[1332,
    55,
    49],⟨areaIndex (4,7,8),true,(95807/250000)⟩⟩,
    .regular ⟨.polynomial 35,[1329,
    21,
    1327],⟨areaIndex (5,6,8),true,(66793/200000)⟩⟩]
def state165 : List Endpoint := [⟨areaIndex (5,6,8),true,(66793/200000)⟩,
    ⟨areaIndex (4,7,8),true,(95807/250000)⟩,
    ⟨areaIndex (4,6,8),true,(58301/200000)⟩,
    ⟨areaIndex (2,5,8),true,(6371/15625)⟩,
    ⟨areaIndex (1,7,9),true,(346339/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(380537/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321013/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(45929/125000)⟩] ++ state164
theorem checked165 : replayFast facts clauses state164 steps165 = some state165 := by decide +kernel

def steps166 : List Step := [.regular ⟨.polynomial 36,[1330,
    21,
    51],⟨areaIndex (5,7,8),true,(108253/250000)⟩⟩,
    .regular ⟨.polynomial 37,[1384,
    1388,
    12],⟨areaIndex (6,7,8),false,(442707/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[28,
    1363,
    1383,
    6,
    12],⟨areaIndex (0,1,9),true,(187413/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[31,
    1350,
    57,
    45,
    41],⟨areaIndex (2,4,9),true,(30561/250000)⟩⟩,
    .regular ⟨.polynomial 39,[22,
    7,
    20,
    64,
    1405],⟨areaIndex (2,3,5),true,(23191/125000)⟩⟩,
    .regular ⟨.polynomial 10,[1407,
    1349,
    19,
    1193,
    1388],⟨areaIndex (2,3,8),true,(122413/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[22,
    50,
    1408,
    1401,
    1411],⟨areaIndex (0,5,8),true,(148441/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[1129,
    18,
    1409,
    1394,
    1390],⟨areaIndex (0,2,6),true,(114603/1000000)⟩⟩]
def state166 : List Endpoint := [⟨areaIndex (0,2,6),true,(114603/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(148441/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122413/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(23191/125000)⟩,
    ⟨areaIndex (2,4,9),true,(30561/250000)⟩,
    ⟨areaIndex (0,1,9),true,(187413/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(442707/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(108253/250000)⟩] ++ state165
theorem checked166 : replayFast facts clauses state165 steps166 = some state166 := by decide +kernel

def steps167 : List Step := [.regular ⟨.polynomial 63,[1410,
    1336,
    1389,
    112,
    41],⟨areaIndex (2,8,9),true,(74549/500000)⟩⟩,
    .regular ⟨.polynomial 40,[63,
    45,
    35,
    1356,
    44],⟨areaIndex (0,3,9),true,(26621/200000)⟩⟩,
    .regular ⟨.polynomial 40,[64,
    46,
    36,
    1357,
    48],⟨areaIndex (4,7,9),true,(30931/250000)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    4,
    25,
    23,
    1394],⟨areaIndex (0,3,5),true,(100267/500000)⟩⟩,
    .regular ⟨.polynomial 41,[27,
    11,
    24,
    1356,
    1395],⟨areaIndex (3,5,7),true,(102153/500000)⟩⟩,
    .regular ⟨.polynomial 57,[32,
    2,
    39,
    1352,
    47],⟨areaIndex (0,4,9),true,(116287/1000000)⟩⟩,
    .regular ⟨.polynomial 65,[27,
    25,
    58,
    1401,
    1397],⟨areaIndex (0,4,6),true,(34293/200000)⟩⟩,
    .regular ⟨.polynomial 58,[1402,
    15,
    26,
    61,
    13],⟨areaIndex (0,5,6),true,(170803/1000000)⟩⟩]
def state167 : List Endpoint := [⟨areaIndex (0,5,6),true,(170803/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34293/200000)⟩,
    ⟨areaIndex (0,4,9),true,(116287/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(102153/500000)⟩,
    ⟨areaIndex (0,3,5),true,(100267/500000)⟩,
    ⟨areaIndex (4,7,9),true,(30931/250000)⟩,
    ⟨areaIndex (0,3,9),true,(26621/200000)⟩,
    ⟨areaIndex (2,8,9),true,(74549/500000)⟩] ++ state166
theorem checked167 : replayFast facts clauses state166 steps167 = some state167 := by decide +kernel

def steps168 : List Step := [.regular ⟨.polynomial 54,[178,
    18,
    1379,
    1371,
    48],⟨areaIndex (1,4,6),true,(21733/200000)⟩⟩,
    .regular ⟨.polynomial 55,[179,
    17,
    1380,
    1371,
    49],⟨areaIndex (1,5,6),true,(60763/500000)⟩⟩,
    .regular ⟨.polynomial 43,[24,
    1357,
    43,
    1365,
    55],⟨areaIndex (1,4,9),true,(152583/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1169,
    20,
    1207,
    59,
    17],⟨areaIndex (2,4,7),true,(127351/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1374,
    59,
    1170,
    20,
    52],⟨areaIndex (5,6,7),true,(132451/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[62,
    21,
    52,
    0,
    19],⟨areaIndex (3,5,6),true,(160183/1000000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    55] ⟨areaIndex (0,4,8),true,(14119/100000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [64,
    1381] ⟨areaIndex (2,3,6),true,(263/2500)⟩]
def state168 : List Endpoint := [⟨areaIndex (2,3,6),true,(263/2500)⟩,
    ⟨areaIndex (0,4,8),true,(14119/100000)⟩,
    ⟨areaIndex (3,5,6),true,(160183/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(132451/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(127351/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(152583/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(60763/500000)⟩,
    ⟨areaIndex (1,4,6),true,(21733/200000)⟩] ++ state167
theorem checked168 : replayFast facts clauses state167 steps168 = some state168 := by decide +kernel

def steps169 : List Step := [.support 49 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [33,
    1328] ⟨areaIndex (1,2,3),true,(17087/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1434,
    1386,
    1406,
    22,
    43,
    0,
    19],⟨areaIndex (2,3,9),true,(14767/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1429,
    1380,
    10,
    18,
    39,
    6,
    1367],⟨areaIndex (4,6,7),true,(141027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    1355,
    1408,
    54,
    15,
    5,
    1372],⟨areaIndex (3,5,9),false,(157113/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[61,
    1356,
    1409,
    55,
    41,
    1,
    1364],⟨areaIndex (4,7,9),false,(204027/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    1357,
    1410,
    56,
    41,
    8,
    1360],⟨areaIndex (5,7,9),false,(471401/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1413,
    69,
    41,
    1417,
    1431,
    1218],⟨areaIndex (2,6,8),false,(424541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1411,
    1386,
    14,
    193,
    38,
    25,
    1380],⟨areaIndex (3,6,8),true,(181433/1000000)⟩⟩]
def state169 : List Endpoint := [⟨areaIndex (3,6,8),true,(181433/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(424541/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(471401/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(204027/500000)⟩,
    ⟨areaIndex (3,5,9),false,(157113/500000)⟩,
    ⟨areaIndex (4,6,7),true,(141027/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(14767/100000)⟩,
    ⟨areaIndex (1,2,3),true,(17087/125000)⟩] ++ state168
theorem checked169 : replayFast facts clauses state168 steps169 = some state169 := by decide +kernel

def steps170 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1410,
    1386,
    14,
    194,
    13,
    28,
    1371],⟨areaIndex (4,6,9),true,(52753/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1400,
    6,
    1397,
    16,
    39,
    1380,
    69],⟨areaIndex (3,6,9),true,(27003/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1382,
    1368,
    1377,
    1381,
    52,
    51,
    1436],⟨areaIndex (0,2,9),true,(98103/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1383,
    1369,
    1378,
    1382,
    1435,
    20,
    46],⟨areaIndex (0,6,9),true,(30083/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1384,
    1370,
    1379,
    1383,
    51,
    49,
    1420],⟨areaIndex (0,7,9),true,(202931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1385,
    1371,
    1380,
    1384,
    45,
    1406,
    42],⟨areaIndex (1,5,9),true,(194539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1386,
    1372,
    1381,
    1385,
    33,
    1394,
    41],⟨areaIndex (2,5,9),true,(10353/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1387,
    1373,
    1382,
    1386,
    17,
    1381,
    39],⟨areaIndex (5,6,9),true,(73983/500000)⟩⟩]
def state170 : List Endpoint := [⟨areaIndex (5,6,9),true,(73983/500000)⟩,
    ⟨areaIndex (2,5,9),true,(10353/62500)⟩,
    ⟨areaIndex (1,5,9),true,(194539/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(202931/500000)⟩,
    ⟨areaIndex (0,6,9),true,(30083/200000)⟩,
    ⟨areaIndex (0,2,9),true,(98103/250000)⟩,
    ⟨areaIndex (3,6,9),true,(27003/200000)⟩,
    ⟨areaIndex (4,6,9),true,(52753/500000)⟩] ++ state169
theorem checked170 : replayFast facts clauses state169 steps170 = some state170 := by decide +kernel

def steps171 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1388,
    1374,
    1383,
    1387,
    27,
    1381,
    39],⟨areaIndex (5,7,9),true,(34701/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1377,
    92,
    1375,
    30,
    1436,
    53,
    34],⟨areaIndex (0,5,9),true,(69/500)⟩⟩,
    .regular ⟨.polynomial 20,[1442,
    34,
    18],⟨areaIndex (0,2,3),true,(312803/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[27,
    35,
    1397],⟨areaIndex (0,2,5),true,(189203/500000)⟩⟩,
    .regular ⟨.polynomial 50,[1425,
    34,
    1387],⟨areaIndex (0,3,8),true,(63821/200000)⟩⟩,
    .regular ⟨.polynomial 24,[30,
    1432,
    18],⟨areaIndex (0,4,7),true,(101373/250000)⟩⟩,
    .regular ⟨.polynomial 25,[30,
    1433,
    25],⟨areaIndex (0,5,7),true,(198127/500000)⟩⟩,
    .regular ⟨.polynomial 26,[1428,
    11,
    1375],⟨areaIndex (0,6,8),true,(67283/200000)⟩⟩]
def state171 : List Endpoint := [⟨areaIndex (0,6,8),true,(67283/200000)⟩,
    ⟨areaIndex (0,5,7),true,(198127/500000)⟩,
    ⟨areaIndex (0,4,7),true,(101373/250000)⟩,
    ⟨areaIndex (0,3,8),true,(63821/200000)⟩,
    ⟨areaIndex (0,2,5),true,(189203/500000)⟩,
    ⟨areaIndex (0,2,3),true,(312803/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(69/500)⟩,
    ⟨areaIndex (5,7,9),true,(34701/200000)⟩] ++ state170
theorem checked171 : replayFast facts clauses state170 steps171 = some state171 := by decide +kernel

def steps172 : List Step := [.regular ⟨.polynomial 59,[1431,
    1429,
    11],⟨areaIndex (7,8,9),false,(186629/500000)⟩⟩,
    .regular ⟨.polynomial 29,[31,
    1422,
    27],⟨areaIndex (1,3,5),true,(374709/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1423,
    1413,
    18],⟨areaIndex (1,3,8),true,(367433/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[1424,
    1413,
    17],⟨areaIndex (1,3,9),true,(64203/200000)⟩⟩,
    .regular ⟨.polynomial 32,[1413,
    14,
    1382],⟨areaIndex (1,5,8),true,(380539/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[44,
    14,
    1383],⟨areaIndex (2,5,8),true,(203873/500000)⟩⟩,
    .regular ⟨.polynomial 51,[1388,
    21,
    1382],⟨areaIndex (4,6,8),true,(145753/500000)⟩⟩,
    .regular ⟨.polynomial 34,[1389,
    44,
    106],⟨areaIndex (4,7,8),true,(5988/15625)⟩⟩]
def state172 : List Endpoint := [⟨areaIndex (4,7,8),true,(5988/15625)⟩,
    ⟨areaIndex (4,6,8),true,(145753/500000)⟩,
    ⟨areaIndex (2,5,8),true,(203873/500000)⟩,
    ⟨areaIndex (1,5,8),true,(380539/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(64203/200000)⟩,
    ⟨areaIndex (1,3,8),true,(367433/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(374709/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(186629/500000)⟩] ++ state171
theorem checked172 : replayFast facts clauses state171 steps172 = some state172 := by decide +kernel

def steps173 : List Step := [.regular ⟨.polynomial 35,[1386,
    16,
    1384],⟨areaIndex (5,6,8),true,(166983/500000)⟩⟩,
    .regular ⟨.polynomial 36,[1387,
    16,
    108],⟨areaIndex (5,7,8),true,(433013/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1441,
    1445,
    10],⟨areaIndex (6,7,8),false,(88541/200000)⟩⟩,
    .regular ⟨.polynomial 61,[22,
    1420,
    1440,
    63,
    10],⟨areaIndex (0,1,9),true,(23427/125000)⟩⟩,
    .regular ⟨.polynomial 52,[25,
    1407,
    46,
    34,
    98],⟨areaIndex (2,4,9),true,(122247/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[18,
    7,
    17,
    55,
    1462],⟨areaIndex (2,3,5),true,(185531/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1464,
    1406,
    17,
    1250,
    1445],⟨areaIndex (2,3,8),true,(61207/500000)⟩⟩,
    .regular ⟨.polynomial 11,[19,
    40,
    1465,
    1458,
    1468],⟨areaIndex (0,5,8),true,(37111/250000)⟩⟩]
def state173 : List Endpoint := [⟨areaIndex (0,5,8),true,(37111/250000)⟩,
    ⟨areaIndex (2,3,8),true,(61207/500000)⟩,
    ⟨areaIndex (2,3,5),true,(185531/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(122247/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(23427/125000)⟩,
    ⟨areaIndex (6,7,8),false,(88541/200000)⟩,
    ⟨areaIndex (5,7,8),true,(433013/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(166983/500000)⟩] ++ state172
theorem checked173 : replayFast facts clauses state172 steps173 = some state173 := by decide +kernel

def steps174 : List Step := [.regular ⟨.polynomial 40,[50,
    100,
    27,
    1411,
    35],⟨areaIndex (0,3,9),true,(133109/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[51,
    101,
    28,
    1412,
    103],⟨areaIndex (4,7,9),true,(123727/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    0,
    29,
    1405,
    36],⟨areaIndex (0,4,9),true,(11629/100000)⟩⟩,
    .regular ⟨.polynomial 65,[21,
    19,
    44,
    1454,
    1450],⟨areaIndex (0,4,6),true,(10717/62500)⟩⟩,
    .regular ⟨.polynomial 58,[1455,
    11,
    20,
    47,
    9],⟨areaIndex (0,5,6),true,(170807/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[231,
    14,
    1432,
    1424,
    38],⟨areaIndex (1,4,6),true,(108667/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[232,
    13,
    1433,
    1424,
    39],⟨areaIndex (1,5,6),true,(15191/125000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    1410,
    33,
    1418,
    43],⟨areaIndex (1,4,9),true,(76293/500000)⟩⟩]
def state174 : List Endpoint := [⟨areaIndex (1,4,9),true,(76293/500000)⟩,
    ⟨areaIndex (1,5,6),true,(15191/125000)⟩,
    ⟨areaIndex (1,4,6),true,(108667/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170807/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(10717/62500)⟩,
    ⟨areaIndex (0,4,9),true,(11629/100000)⟩,
    ⟨areaIndex (4,7,9),true,(123727/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(133109/1000000)⟩] ++ state173
theorem checked174 : replayFast facts clauses state173 steps174 = some state174 := by decide +kernel

def steps175 : List Step := [.regular ⟨.polynomial 44,[1222,
    16,
    1260,
    45,
    13],⟨areaIndex (2,4,7),true,(63677/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1427,
    112,
    1223,
    16,
    42],⟨areaIndex (5,6,7),true,(33113/250000)⟩⟩,
    .regular ⟨.polynomial 56,[115,
    17,
    42,
    0,
    15],⟨areaIndex (3,5,6),true,(32037/200000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    108] ⟨areaIndex (0,4,8),true,(141191/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[1485,
    1437,
    1457,
    16,
    33,
    51,
    13],⟨areaIndex (2,3,9),true,(147671/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1480,
    1431,
    8,
    69,
    31,
    4,
    1418],⟨areaIndex (4,6,7),true,(14103/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1481,
    1432,
    9,
    70,
    1462,
    1266,
    20],⟨areaIndex (6,7,8),true,(62903/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[112,
    1407,
    1460,
    43,
    33,
    1,
    1415],⟨areaIndex (4,7,9),false,(408051/1000000)⟩⟩]
def state175 : List Endpoint := [⟨areaIndex (4,7,9),false,(408051/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(62903/250000)⟩,
    ⟨areaIndex (4,6,7),true,(14103/100000)⟩,
    ⟨areaIndex (2,3,9),true,(147671/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(141191/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(32037/200000)⟩,
    ⟨areaIndex (5,6,7),true,(33113/250000)⟩,
    ⟨areaIndex (2,4,7),true,(63677/500000)⟩] ++ state174
theorem checked175 : replayFast facts clauses state174 steps175 = some state175 := by decide +kernel

def steps176 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[113,
    1408,
    1461,
    44,
    33,
    6,
    1411],⟨areaIndex (5,7,9),false,(471399/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[1464,
    2,
    33,
    1468,
    1464],⟨areaIndex (0,6,8),false,(131877/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1465,
    3,
    34,
    1469,
    1483,
    1270],⟨areaIndex (2,6,8),false,(424539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1463,
    1438,
    13,
    245,
    32,
    20,
    1432],⟨areaIndex (3,6,8),true,(90717/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1462,
    1438,
    13,
    246,
    12,
    23,
    1423],⟨areaIndex (4,6,9),true,(105507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1452,
    7,
    1449,
    15,
    33,
    1432,
    121],⟨areaIndex (3,6,9),true,(16877/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1434,
    1420,
    1429,
    1433,
    1486,
    18,
    38],⟨areaIndex (0,6,9),true,(150417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1435,
    1421,
    1430,
    1434,
    102,
    41,
    1471],⟨areaIndex (0,7,9),true,(81173/200000)⟩⟩]
def state176 : List Endpoint := [⟨areaIndex (0,7,9),true,(81173/200000)⟩,
    ⟨areaIndex (0,6,9),true,(150417/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(16877/125000)⟩,
    ⟨areaIndex (4,6,9),true,(105507/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(90717/500000)⟩,
    ⟨areaIndex (2,6,8),false,(424539/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(131877/250000)⟩,
    ⟨areaIndex (5,7,9),false,(471399/1000000)⟩] ++ state175
theorem checked176 : replayFast facts clauses state175 steps176 = some state176 := by decide +kernel

def steps177 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1436,
    1422,
    1431,
    1435,
    38,
    1457,
    35],⟨areaIndex (1,5,9),true,(194541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1437,
    1423,
    1432,
    1436,
    27,
    1445,
    35],⟨areaIndex (2,5,9),true,(165649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1438,
    1424,
    1433,
    1437,
    15,
    1432,
    33],⟨areaIndex (5,6,9),true,(147967/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1427,
    142,
    1425,
    25,
    1486,
    44,
    27],⟨areaIndex (0,5,9),true,(69001/500000)⟩⟩,
    .regular ⟨.polynomial 21,[24,
    84,
    1447],⟨areaIndex (0,2,4),true,(15163/40000)⟩⟩,
    .regular ⟨.polynomial 22,[24,
    85,
    1447],⟨areaIndex (0,2,5),true,(37841/100000)⟩⟩,
    .regular ⟨.polynomial 50,[1475,
    29,
    1437],⟨areaIndex (0,3,8),true,(319109/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[27,
    1482,
    17],⟨areaIndex (0,4,7),true,(202751/500000)⟩⟩]
def state177 : List Endpoint := [⟨areaIndex (0,4,7),true,(202751/500000)⟩,
    ⟨areaIndex (0,3,8),true,(319109/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(37841/100000)⟩,
    ⟨areaIndex (0,2,4),true,(15163/40000)⟩,
    ⟨areaIndex (0,5,9),true,(69001/500000)⟩,
    ⟨areaIndex (5,6,9),true,(147967/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(165649/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(194541/1000000)⟩] ++ state176
theorem checked177 : replayFast facts clauses state176 steps177 = some state177 := by decide +kernel

def steps178 : List Step := [.regular ⟨.polynomial 25,[27,
    1483,
    22],⟨areaIndex (0,5,7),true,(396259/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1478,
    10,
    1425],⟨areaIndex (0,6,8),true,(336417/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[27,
    1471,
    23],⟨areaIndex (1,3,5),true,(374713/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1472,
    1462,
    15],⟨areaIndex (1,3,8),true,(183717/500000)⟩⟩,
    .regular ⟨.polynomial 31,[1473,
    1462,
    14],⟨areaIndex (1,3,9),true,(40127/125000)⟩⟩,
    .regular ⟨.polynomial 32,[1462,
    12,
    1431],⟨areaIndex (1,5,8),true,(380541/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[93,
    12,
    1432],⟨areaIndex (2,5,8),true,(407747/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1437,
    18,
    1431],⟨areaIndex (4,6,8),true,(291507/1000000)⟩⟩]
def state178 : List Endpoint := [⟨areaIndex (4,6,8),true,(291507/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(407747/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(380541/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(40127/125000)⟩,
    ⟨areaIndex (1,3,8),true,(183717/500000)⟩,
    ⟨areaIndex (1,3,5),true,(374713/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(336417/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(396259/1000000)⟩] ++ state177
theorem checked178 : replayFast facts clauses state177 steps178 = some state178 := by decide +kernel

def steps179 : List Step := [.regular ⟨.polynomial 34,[1438,
    38,
    155],⟨areaIndex (4,7,8),true,(76647/200000)⟩⟩,
    .regular ⟨.polynomial 35,[1435,
    14,
    1433],⟨areaIndex (5,6,8),true,(333967/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1489,
    1493,
    8],⟨areaIndex (6,7,8),false,(442703/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[13,
    31,
    1509,
    1502,
    1512],⟨areaIndex (0,5,8),true,(29689/200000)⟩⟩,
    .regular ⟨.polynomial 40,[41,
    144,
    20,
    1455,
    28],⟨areaIndex (0,3,9),true,(16639/125000)⟩⟩,
    .regular ⟨.polynomial 40,[42,
    145,
    21,
    1456,
    147],⟨areaIndex (4,7,9),true,(7733/62500)⟩⟩,
    .regular ⟨.polynomial 14,[125,
    2,
    15,
    13,
    1493],⟨areaIndex (0,3,5),true,(40109/200000)⟩⟩,
    .regular ⟨.polynomial 57,[19,
    1,
    23,
    1450,
    30],⟨areaIndex (0,4,9),true,(29073/250000)⟩⟩]
def state179 : List Endpoint := [⟨areaIndex (0,4,9),true,(29073/250000)⟩,
    ⟨areaIndex (0,3,5),true,(40109/200000)⟩,
    ⟨areaIndex (4,7,9),true,(7733/62500)⟩,
    ⟨areaIndex (0,3,9),true,(16639/125000)⟩,
    ⟨areaIndex (0,5,8),true,(29689/200000)⟩,
    ⟨areaIndex (6,7,8),false,(442703/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(333967/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(76647/200000)⟩] ++ state178
theorem checked179 : replayFast facts clauses state178 steps179 = some state179 := by decide +kernel

def steps180 : List Step := [.regular ⟨.polynomial 65,[16,
    14,
    36,
    1499,
    1495],⟨areaIndex (0,4,6),true,(171477/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[1500,
    7,
    15,
    39,
    6],⟨areaIndex (0,5,6),true,(170809/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[1498,
    1442,
    1495,
    35,
    32],⟨areaIndex (7,8,9),true,(166509/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[277,
    11,
    1478,
    1470,
    32],⟨areaIndex (1,4,6),true,(27167/250000)⟩⟩,
    .regular ⟨.polynomial 55,[278,
    10,
    1479,
    1470,
    33],⟨areaIndex (1,5,6),true,(121529/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1267,
    12,
    1305,
    39,
    10],⟨areaIndex (2,4,7),true,(31839/250000)⟩⟩,
    .regular ⟨.polynomial 45,[1472,
    39,
    1268,
    12,
    35],⟨areaIndex (5,6,7),true,(132453/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[160,
    13,
    35,
    0,
    12],⟨areaIndex (3,5,6),true,(160187/1000000)⟩⟩]
def state180 : List Endpoint := [⟨areaIndex (3,5,6),true,(160187/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(132453/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(31839/250000)⟩,
    ⟨areaIndex (1,5,6),true,(121529/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(27167/250000)⟩,
    ⟨areaIndex (7,8,9),true,(166509/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170809/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(171477/1000000)⟩] ++ state179
theorem checked180 : replayFast facts clauses state179 steps180 = some state180 := by decide +kernel

def steps181 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1523,
    1474,
    6,
    112,
    24,
    2,
    1461],⟨areaIndex (4,6,7),true,(17629/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[39,
    1449,
    1502,
    34,
    1521,
    1518],⟨areaIndex (0,3,9),false,(438997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[40,
    1450,
    1503,
    35,
    11,
    2,
    1467],⟨areaIndex (3,5,9),false,(314223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[41,
    1451,
    1504,
    36,
    26,
    4,
    1454],⟨areaIndex (5,7,9),false,(235699/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1507,
    45,
    26,
    1511,
    1525,
    1312],⟨areaIndex (2,6,8),false,(53067/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1492,
    4,
    1489,
    9,
    24,
    1472,
    161],⟨areaIndex (3,6,9),true,(135017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1474,
    1460,
    1469,
    1473,
    83,
    33,
    1528],⟨areaIndex (0,2,9),true,(12263/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1475,
    1461,
    1470,
    1474,
    1527,
    14,
    29],⟨areaIndex (0,6,9),true,(75209/500000)⟩⟩]
def state181 : List Endpoint := [⟨areaIndex (0,6,9),true,(75209/500000)⟩,
    ⟨areaIndex (0,2,9),true,(12263/31250)⟩,
    ⟨areaIndex (3,6,9),true,(135017/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(53067/125000)⟩,
    ⟨areaIndex (5,7,9),false,(235699/500000)⟩,
    ⟨areaIndex (3,5,9),false,(314223/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(438997/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(17629/125000)⟩] ++ state180
theorem checked181 : replayFast facts clauses state180 steps181 = some state181 := by decide +kernel

def steps182 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1476,
    1462,
    1471,
    1475,
    143,
    32,
    1512],⟨areaIndex (0,7,9),true,(405867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1477,
    1463,
    1472,
    1476,
    30,
    1498,
    27],⟨areaIndex (1,5,9),true,(97271/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1466,
    15,
    1464,
    20,
    1525,
    33,
    22],⟨areaIndex (0,5,9),true,(138003/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[1512,
    22,
    1474],⟨areaIndex (0,3,8),true,(39889/125000)⟩⟩,
    .regular ⟨.polynomial 24,[19,
    1519,
    11],⟨areaIndex (0,4,7),true,(405509/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    1520,
    14],⟨areaIndex (0,5,7),true,(198131/500000)⟩⟩,
    .regular ⟨.polynomial 26,[1515,
    6,
    1462],⟨areaIndex (0,6,8),true,(168209/500000)⟩⟩,
    .regular ⟨.polynomial 29,[18,
    1508,
    15],⟨areaIndex (1,3,5),true,(93679/250000)⟩⟩]
def state182 : List Endpoint := [⟨areaIndex (1,3,5),true,(93679/250000)⟩,
    ⟨areaIndex (0,6,8),true,(168209/500000)⟩,
    ⟨areaIndex (0,5,7),true,(198131/500000)⟩,
    ⟨areaIndex (0,4,7),true,(405509/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(39889/125000)⟩,
    ⟨areaIndex (0,5,9),true,(138003/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(97271/500000)⟩,
    ⟨areaIndex (0,7,9),true,(405867/1000000)⟩] ++ state181
theorem checked182 : replayFast facts clauses state181 steps182 = some state182 := by decide +kernel

def steps183 : List Step := [.regular ⟨.polynomial 31,[1509,
    1498,
    10],⟨areaIndex (1,3,9),true,(321017/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[1498,
    7,
    1467],⟨areaIndex (1,5,8),true,(190271/500000)⟩⟩,
    .regular ⟨.polynomial 34,[1472,
    28,
    23],⟨areaIndex (4,7,8),true,(383237/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1469,
    98,
    24],⟨areaIndex (5,7,8),true,(216507/500000)⟩⟩,
    .regular ⟨.polynomial 37,[1523,
    1527,
    5],⟨areaIndex (6,7,8),false,(221351/500000)⟩⟩,
    .regular ⟨.polynomial 52,[14,
    1488,
    29,
    64,
    19],⟨areaIndex (2,4,9),true,(489/4000)⟩⟩,
    .regular ⟨.polynomial 10,[1544,
    1486,
    10,
    1330,
    1525],⟨areaIndex (2,3,8),true,(24483/200000)⟩⟩,
    .regular ⟨.polynomial 40,[31,
    179,
    14,
    1490,
    21],⟨areaIndex (4,7,9),true,(12373/100000)⟩⟩]
def state183 : List Endpoint := [⟨areaIndex (4,7,9),true,(12373/100000)⟩,
    ⟨areaIndex (2,3,8),true,(24483/200000)⟩,
    ⟨areaIndex (2,4,9),true,(489/4000)⟩,
    ⟨areaIndex (6,7,8),false,(221351/500000)⟩,
    ⟨areaIndex (5,7,8),true,(216507/500000)⟩,
    ⟨areaIndex (4,7,8),true,(383237/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(190271/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321017/1000000)⟩] ++ state182
theorem checked183 : replayFast facts clauses state182 steps183 = some state183 := by decide +kernel

def steps184 : List Step := [.regular ⟨.polynomial 41,[159,
    4,
    10,
    1488,
    1527],⟨areaIndex (3,5,7),true,(51077/250000)⟩⟩,
    .regular ⟨.polynomial 57,[14,
    1,
    16,
    1484,
    21],⟨areaIndex (0,4,9),true,(116293/1000000)⟩⟩,
    .regular ⟨.polynomial 65,[13,
    11,
    70,
    1533,
    1529],⟨areaIndex (0,4,6),true,(4287/25000)⟩⟩,
    .regular ⟨.polynomial 58,[1534,
    41,
    12,
    28,
    6],⟨areaIndex (0,5,6),true,(170811/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[11,
    1487,
    18,
    1495,
    25],⟨areaIndex (1,4,9),true,(152589/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1299,
    10,
    1337,
    28,
    8],⟨areaIndex (2,4,7),true,(127357/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1504,
    71,
    1300,
    44,
    25],⟨areaIndex (5,6,7),true,(66227/500000)⟩⟩,
    .regular ⟨.polynomial 56,[192,
    45,
    67,
    0,
    10],⟨areaIndex (3,5,6),true,(40047/250000)⟩⟩]
def state184 : List Endpoint := [⟨areaIndex (3,5,6),true,(40047/250000)⟩,
    ⟨areaIndex (5,6,7),true,(66227/500000)⟩,
    ⟨areaIndex (2,4,7),true,(127357/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(152589/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(170811/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(4287/25000)⟩,
    ⟨areaIndex (0,4,9),true,(116293/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(51077/250000)⟩] ++ state183
theorem checked184 : replayFast facts clauses state183 steps184 = some state184 := by decide +kernel

def steps185 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1555,
    1506,
    4,
    144,
    167,
    1511,
    7],⟨areaIndex (3,6,7),true,(70193/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1556,
    1507,
    5,
    145,
    20,
    3,
    1494],⟨areaIndex (4,6,7),true,(141033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[72,
    1482,
    1535,
    26,
    169,
    1,
    1498],⟨areaIndex (3,7,9),true,(57/400)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[73,
    1483,
    1536,
    27,
    22,
    1,
    1491],⟨areaIndex (4,7,9),false,(204023/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[74,
    1484,
    1537,
    28,
    22,
    5,
    1487],⟨areaIndex (5,7,9),false,(471397/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1540,
    78,
    22,
    1544,
    1558,
    1345],⟨areaIndex (2,6,8),false,(84907/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1538,
    1513,
    42,
    320,
    58,
    15,
    1507],⟨areaIndex (3,6,8),true,(36287/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[1537,
    1513,
    42,
    321,
    10,
    17,
    1498],⟨areaIndex (4,6,9),true,(26377/250000)⟩⟩]
def state185 : List Endpoint := [⟨areaIndex (4,6,9),true,(26377/250000)⟩,
    ⟨areaIndex (3,6,8),true,(36287/200000)⟩,
    ⟨areaIndex (2,6,8),false,(84907/200000)⟩,
    ⟨areaIndex (5,7,9),false,(471397/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(204023/500000)⟩,
    ⟨areaIndex (3,7,9),true,(57/400)⟩,
    ⟨areaIndex (4,6,7),true,(141033/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70193/500000)⟩] ++ state184
theorem checked185 : replayFast facts clauses state184 steps185 = some state185 := by decide +kernel

def steps186 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1508,
    1494,
    1503,
    1507,
    1560,
    13,
    25],⟨areaIndex (0,6,9),true,(150419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1509,
    1495,
    1504,
    1508,
    176,
    28,
    1545],⟨areaIndex (0,7,9),true,(101467/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1510,
    1496,
    1505,
    1509,
    26,
    1531,
    24],⟨areaIndex (1,5,9),true,(194543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1511,
    1497,
    1506,
    1510,
    11,
    1505,
    57],⟨areaIndex (5,6,9),true,(2312/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1500,
    49,
    1498,
    20,
    1559,
    30,
    56],⟨areaIndex (0,5,9),true,(34501/250000)⟩⟩,
    .regular ⟨.polynomial 22,[17,
    157,
    1519],⟨areaIndex (0,2,5),true,(189207/500000)⟩⟩,
    .regular ⟨.polynomial 23,[1566,
    1553,
    13],⟨areaIndex (0,3,7),true,(163193/500000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    1554,
    13],⟨areaIndex (0,4,7),true,(405513/1000000)⟩⟩]
def state186 : List Endpoint := [⟨areaIndex (0,4,7),true,(405513/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(163193/500000)⟩,
    ⟨areaIndex (0,2,5),true,(189207/500000)⟩,
    ⟨areaIndex (0,5,9),true,(34501/250000)⟩,
    ⟨areaIndex (5,6,9),true,(2312/15625)⟩,
    ⟨areaIndex (1,5,9),true,(194543/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(101467/250000)⟩,
    ⟨areaIndex (0,6,9),true,(150419/1000000)⟩] ++ state185
theorem checked186 : replayFast facts clauses state185 steps186 = some state186 := by decide +kernel

def steps187 : List Step := [.regular ⟨.polynomial 25,[20,
    1555,
    17],⟨areaIndex (0,5,7),true,(79253/200000)⟩⟩,
    .regular ⟨.polynomial 26,[1550,
    8,
    1497],⟨areaIndex (0,6,8),true,(336419/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1543,
    1533,
    11],⟨areaIndex (1,3,8),true,(73487/200000)⟩⟩,
    .regular ⟨.polynomial 32,[1532,
    8,
    1501],⟨areaIndex (1,5,8),true,(380543/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1506,
    12,
    1500],⟨areaIndex (4,6,8),true,(72877/250000)⟩⟩,
    .regular ⟨.polynomial 34,[1507,
    29,
    58],⟨areaIndex (4,7,8),true,(383239/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1504,
    10,
    1502],⟨areaIndex (5,6,8),true,(20873/62500)⟩⟩,
    .regular ⟨.polynomial 37,[1558,
    1562,
    5],⟨areaIndex (6,7,8),false,(442701/1000000)⟩⟩]
def state187 : List Endpoint := [⟨areaIndex (6,7,8),false,(442701/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(20873/62500)⟩,
    ⟨areaIndex (4,7,8),true,(383239/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(72877/250000)⟩,
    ⟨areaIndex (1,5,8),true,(380543/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(73487/200000)⟩,
    ⟨areaIndex (0,6,8),true,(336419/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(79253/200000)⟩] ++ state186
theorem checked187 : replayFast facts clauses state186 steps187 = some state187 := by decide +kernel

def steps188 : List Step := [.regular ⟨.polynomial 11,[10,
    100,
    1578,
    1571,
    1581],⟨areaIndex (0,5,8),true,(74223/500000)⟩⟩,
    .regular ⟨.polynomial 12,[1299,
    7,
    1579,
    1564,
    1560],⟨areaIndex (0,2,6),true,(28651/250000)⟩⟩,
    .regular ⟨.polynomial 40,[32,
    23,
    16,
    1525,
    22],⟨areaIndex (0,3,9),true,(33279/250000)⟩⟩,
    .regular ⟨.polynomial 41,[12,
    39,
    10,
    1523,
    1562],⟨areaIndex (3,5,7),true,(204309/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[15,
    36,
    18,
    1519,
    23],⟨areaIndex (0,4,9),true,(58147/500000)⟩⟩,
    .regular ⟨.polynomial 65,[13,
    11,
    105,
    1568,
    1564],⟨areaIndex (0,4,6),true,(85741/500000)⟩⟩,
    .regular ⟨.polynomial 58,[1569,
    7,
    12,
    31,
    6],⟨areaIndex (0,5,6),true,(42703/250000)⟩⟩,
    .regular ⟨.polynomial 54,[345,
    10,
    1546,
    1538,
    25],⟨areaIndex (1,4,6),true,(108669/1000000)⟩⟩]
def state188 : List Endpoint := [⟨areaIndex (1,4,6),true,(108669/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(42703/250000)⟩,
    ⟨areaIndex (0,4,6),true,(85741/500000)⟩,
    ⟨areaIndex (0,4,9),true,(58147/500000)⟩,
    ⟨areaIndex (3,5,7),true,(204309/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(33279/250000)⟩,
    ⟨areaIndex (0,2,6),true,(28651/250000)⟩,
    ⟨areaIndex (0,5,8),true,(74223/500000)⟩] ++ state187
theorem checked188 : replayFast facts clauses state187 steps188 = some state188 := by decide +kernel

def steps189 : List Step := [.regular ⟨.polynomial 55,[346,
    9,
    1547,
    1538,
    26],⟨areaIndex (1,5,6),true,(12153/100000)⟩⟩,
    .regular ⟨.polynomial 44,[1335,
    11,
    1373,
    31,
    9],⟨areaIndex (2,4,7),true,(63679/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1540,
    107,
    1336,
    11,
    28],⟨areaIndex (5,6,7),true,(26491/200000)⟩⟩,
    .regular ⟨.polynomial 56,[34,
    12,
    28,
    0,
    11],⟨areaIndex (3,5,6),true,(16019/100000)⟩⟩,
    .support 47 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [15,
    106] ⟨areaIndex (0,4,8),true,(17649/125000)⟩,
    .support 48 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [36,
    1547] ⟨areaIndex (2,3,6),true,(105201/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1593,
    1544,
    7,
    12,
    22,
    4,
    1531],⟨areaIndex (4,6,7),true,(70517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[109,
    1519,
    1572,
    30,
    22,
    4,
    1522],⟨areaIndex (5,7,9),false,(117849/250000)⟩⟩]
def state189 : List Endpoint := [⟨areaIndex (5,7,9),false,(117849/250000)⟩,
    ⟨areaIndex (4,6,7),true,(70517/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105201/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(17649/125000)⟩,
    ⟨areaIndex (3,5,6),true,(16019/100000)⟩,
    ⟨areaIndex (5,6,7),true,(26491/200000)⟩,
    ⟨areaIndex (2,4,7),true,(63679/500000)⟩,
    ⟨areaIndex (1,5,6),true,(12153/100000)⟩] ++ state188
theorem checked189 : replayFast facts clauses state188 steps189 = some state189 := by decide +kernel

def steps190 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1540,
    1526,
    1535,
    1539,
    1592,
    10,
    22],⟨areaIndex (0,6,9),true,(7521/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1541,
    1527,
    1536,
    1540,
    26,
    25,
    1577],⟨areaIndex (0,7,9),true,(405869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1542,
    1528,
    1537,
    1541,
    14,
    1535,
    54],⟨areaIndex (5,7,9),true,(86753/500000)⟩⟩,
    .regular ⟨.polynomial 20,[1595,
    17,
    5],⟨areaIndex (0,2,3),true,(62561/200000)⟩⟩,
    .regular ⟨.polynomial 50,[1577,
    17,
    1539],⟨areaIndex (0,3,8),true,(79779/250000)⟩⟩,
    .regular ⟨.polynomial 24,[15,
    1584,
    6],⟨areaIndex (0,4,7),true,(101379/250000)⟩⟩,
    .regular ⟨.polynomial 25,[15,
    1585,
    11],⟨areaIndex (0,5,7),true,(396267/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1580,
    6,
    1527],⟨areaIndex (0,6,8),true,(16821/50000)⟩⟩]
def state190 : List Endpoint := [⟨areaIndex (0,6,8),true,(16821/50000)⟩,
    ⟨areaIndex (0,5,7),true,(396267/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(101379/250000)⟩,
    ⟨areaIndex (0,3,8),true,(79779/250000)⟩,
    ⟨areaIndex (0,2,3),true,(62561/200000)⟩,
    ⟨areaIndex (5,7,9),true,(86753/500000)⟩,
    ⟨areaIndex (0,7,9),true,(405869/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(7521/50000)⟩] ++ state189
theorem checked190 : replayFast facts clauses state189 steps190 = some state190 := by decide +kernel

def steps191 : List Step := [.regular ⟨.polynomial 29,[15,
    1573,
    12],⟨areaIndex (1,3,5),true,(1171/3125)⟩⟩,
    .regular ⟨.polynomial 36,[1531,
    6,
    86],⟨areaIndex (5,7,8),true,(86603/200000)⟩⟩,
    .regular ⟨.polynomial 37,[1585,
    1589,
    2],⟨areaIndex (6,7,8),false,(4427/10000)⟩⟩,
    .regular ⟨.polynomial 40,[22,
    48,
    9,
    1550,
    81],⟨areaIndex (4,7,9),true,(123731/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[37,
    27,
    7,
    5,
    1587],⟨areaIndex (0,3,5),true,(25069/125000)⟩⟩,
    .regular ⟨.polynomial 57,[40,
    1,
    11,
    1544,
    13],⟨areaIndex (0,4,9),true,(23259/200000)⟩⟩,
    .regular ⟨.polynomial 65,[8,
    6,
    17,
    1593,
    1589],⟨areaIndex (0,4,6),true,(171483/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[1594,
    32,
    7,
    20,
    4],⟨areaIndex (0,5,6),true,(85407/500000)⟩⟩]
def state191 : List Endpoint := [⟨areaIndex (0,5,6),true,(85407/500000)⟩,
    ⟨areaIndex (0,4,6),true,(171483/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(23259/200000)⟩,
    ⟨areaIndex (0,3,5),true,(25069/125000)⟩,
    ⟨areaIndex (4,7,9),true,(123731/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(4427/10000)⟩,
    ⟨areaIndex (5,7,8),true,(86603/200000)⟩,
    ⟨areaIndex (1,3,5),true,(1171/3125)⟩] ++ state190
theorem checked191 : replayFast facts clauses state190 steps191 = some state191 := by decide +kernel

def steps192 : List Step := [.regular ⟨.polynomial 44,[1358,
    34,
    1396,
    17,
    5],⟨areaIndex (2,4,7),true,(127359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1612,
    1563,
    1,
    31,
    11,
    0,
    1550],⟨areaIndex (4,6,7),true,(28207/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[128,
    1538,
    1591,
    17,
    5,
    22,
    1555],⟨areaIndex (3,5,9),false,(314221/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[129,
    1539,
    1592,
    18,
    13,
    1,
    1547],⟨areaIndex (4,7,9),false,(81609/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1595,
    133,
    12,
    1599,
    1613,
    1400],⟨areaIndex (2,6,8),false,(424533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1580,
    3,
    1577,
    29,
    76,
    1560,
    58],⟨areaIndex (3,6,9),true,(67509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1562,
    1548,
    1557,
    1561,
    47,
    16,
    1598],⟨areaIndex (0,7,9),true,(40587/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1563,
    1549,
    1558,
    1562,
    14,
    1584,
    43],⟨areaIndex (1,5,9),true,(12159/62500)⟩⟩]
def state192 : List Endpoint := [⟨areaIndex (1,5,9),true,(12159/62500)⟩,
    ⟨areaIndex (0,7,9),true,(40587/100000)⟩,
    ⟨areaIndex (3,6,9),true,(67509/500000)⟩,
    ⟨areaIndex (2,6,8),false,(424533/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(81609/200000)⟩,
    ⟨areaIndex (3,5,9),false,(314221/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(28207/200000)⟩,
    ⟨areaIndex (2,4,7),true,(127359/1000000)⟩] ++ state191
theorem checked192 : replayFast facts clauses state191 steps192 = some state192 := by decide +kernel

def steps193 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1564,
    1550,
    1559,
    1563,
    63,
    6,
    137],⟨areaIndex (6,7,9),true,(80171/500000)⟩⟩,
    .regular ⟨.polynomial 22,[9,
    39,
    1571],⟨areaIndex (0,2,5),true,(189209/500000)⟩⟩,
    .regular ⟨.polynomial 24,[11,
    1605,
    8],⟨areaIndex (0,4,7),true,(202759/500000)⟩⟩,
    .regular ⟨.polynomial 25,[11,
    1606,
    32],⟨areaIndex (0,5,7),true,(396269/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[1593,
    1582,
    6],⟨areaIndex (1,3,9),true,(160509/500000)⟩⟩,
    .regular ⟨.polynomial 32,[1582,
    5,
    1551],⟨areaIndex (1,5,8),true,(5946/15625)⟩⟩,
    .regular ⟨.polynomial 39,[26,
    119,
    4,
    79,
    1623],⟨areaIndex (2,3,5),true,(37107/200000)⟩⟩,
    .regular ⟨.polynomial 11,[5,
    34,
    1625,
    1618,
    1628],⟨areaIndex (0,5,8),true,(148447/1000000)⟩⟩]
def state193 : List Endpoint := [⟨areaIndex (0,5,8),true,(148447/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(37107/200000)⟩,
    ⟨areaIndex (1,5,8),true,(5946/15625)⟩,
    ⟨areaIndex (1,3,9),true,(160509/500000)⟩,
    ⟨areaIndex (0,5,7),true,(396269/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(202759/500000)⟩,
    ⟨areaIndex (0,2,5),true,(189209/500000)⟩,
    ⟨areaIndex (6,7,9),true,(80171/500000)⟩] ++ state192
theorem checked193 : replayFast facts clauses state192 steps193 = some state193 := by decide +kernel

def steps194 : List Step := [.regular ⟨.polynomial 40,[18,
    69,
    9,
    1571,
    12],⟨areaIndex (0,3,9),true,(133117/1000000)⟩⟩,
    .regular ⟨.polynomial 65,[6,
    25,
    36,
    1612,
    1608],⟨areaIndex (0,4,6),true,(42871/250000)⟩⟩,
    .regular ⟨.polynomial 54,[388,
    53,
    1589,
    1581,
    13],⟨areaIndex (1,4,6),true,(10867/100000)⟩⟩,
    .regular ⟨.polynomial 55,[389,
    52,
    1590,
    1581,
    14],⟨areaIndex (1,5,6),true,(121531/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[7,
    1567,
    12,
    1575,
    17],⟨areaIndex (1,4,9),true,(15259/100000)⟩⟩,
    .regular ⟨.polynomial 45,[1583,
    150,
    1379,
    54,
    16],⟨areaIndex (5,6,7),true,(16557/125000)⟩⟩,
    .regular ⟨.polynomial 56,[77,
    55,
    71,
    0,
    27],⟨areaIndex (3,5,6),true,(160191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[149,
    1559,
    1612,
    38,
    11,
    1,
    1562],⟨areaIndex (5,7,9),false,(94279/200000)⟩⟩]
def state194 : List Endpoint := [⟨areaIndex (5,7,9),false,(94279/200000)⟩,
    ⟨areaIndex (3,5,6),true,(160191/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(16557/125000)⟩,
    ⟨areaIndex (1,4,9),true,(15259/100000)⟩,
    ⟨areaIndex (1,5,6),true,(121531/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(10867/100000)⟩,
    ⟨areaIndex (0,4,6),true,(42871/250000)⟩,
    ⟨areaIndex (0,3,9),true,(133117/1000000)⟩] ++ state193
theorem checked194 : replayFast facts clauses state193 steps194 = some state194 := by decide +kernel

def steps195 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1580,
    1566,
    1575,
    1579,
    9,
    1588,
    129],⟨areaIndex (2,5,9),true,(3313/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[1569,
    118,
    1567,
    29,
    1628,
    13,
    9],⟨areaIndex (0,5,9),true,(27601/200000)⟩⟩,
    .regular ⟨.polynomial 50,[1615,
    9,
    1577],⟨areaIndex (0,3,8),true,(319117/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[9,
    1622,
    25],⟨areaIndex (0,4,7),true,(405519/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[8,
    1609,
    5],⟨areaIndex (1,3,5),true,(187361/500000)⟩⟩,
    .regular ⟨.polynomial 33,[228,
    4,
    1567],⟨areaIndex (2,5,8),true,(101937/250000)⟩⟩,
    .regular ⟨.polynomial 10,[1640,
    1582,
    3,
    1426,
    1621],⟨areaIndex (2,3,8),true,(7651/62500)⟩⟩,
    .regular ⟨.polynomial 57,[5,
    35,
    24,
    1578,
    7],⟨areaIndex (0,4,9),true,(14537/125000)⟩⟩]
def state195 : List Endpoint := [⟨areaIndex (0,4,9),true,(14537/125000)⟩,
    ⟨areaIndex (2,3,8),true,(7651/62500)⟩,
    ⟨areaIndex (2,5,8),true,(101937/250000)⟩,
    ⟨areaIndex (1,3,5),true,(187361/500000)⟩,
    ⟨areaIndex (0,4,7),true,(405519/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(319117/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(27601/200000)⟩,
    ⟨areaIndex (2,5,9),true,(3313/20000)⟩] ++ state194
theorem checked195 : replayFast facts clauses state194 steps195 = some state195 := by decide +kernel

def steps196 : List Step := [.regular ⟨.polynomial 65,[4,
    40,
    51,
    1627,
    1623],⟨areaIndex (0,4,6),true,(34297/200000)⟩⟩,
    .regular ⟨.polynomial 58,[1628,
    66,
    41,
    11,
    38],⟨areaIndex (0,5,6),true,(34163/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[160,
    1570,
    1623,
    49,
    6,
    32,
    1578],⟨areaIndex (4,7,9),false,(102011/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[1623,
    1598,
    16,
    405,
    72,
    4,
    1592],⟨areaIndex (3,6,8),true,(45359/250000)⟩⟩,
    .regular ⟨.polynomial 22,[2,
    66,
    1598],⟨areaIndex (0,2,5),true,(378419/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[4,
    1632,
    35],⟨areaIndex (0,4,7),true,(5069/12500)⟩⟩,
    .regular ⟨.polynomial 25,[4,
    1633,
    16],⟨areaIndex (0,5,7),true,(396271/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1620,
    1610,
    3],⟨areaIndex (1,3,8),true,(91859/250000)⟩⟩]
def state196 : List Endpoint := [⟨areaIndex (1,3,8),true,(91859/250000)⟩,
    ⟨areaIndex (0,5,7),true,(396271/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(5069/12500)⟩,
    ⟨areaIndex (0,2,5),true,(378419/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(45359/250000)⟩,
    ⟨areaIndex (4,7,9),false,(102011/250000)⟩,
    ⟨areaIndex (0,5,6),true,(34163/200000)⟩,
    ⟨areaIndex (0,4,6),true,(34297/200000)⟩] ++ state195
theorem checked196 : replayFast facts clauses state195 steps196 = some state196 := by decide +kernel

def steps197 : List Step := [.regular ⟨.polynomial 40,[8,
    93,
    33,
    1595,
    5],⟨areaIndex (0,3,9),true,(66559/500000)⟩⟩,
    .regular ⟨.polynomial 40,[9,
    94,
    34,
    1596,
    127],⟨areaIndex (4,7,9),true,(30933/250000)⟩⟩,
    .regular ⟨.polynomial 50,[1631,
    1,
    1593],⟨areaIndex (0,3,8),true,(159559/500000)⟩⟩,
    .regular ⟨.polynomial 34,[1585,
    1,
    136],⟨areaIndex (4,7,8),true,(383241/1000000)⟩⟩]
def state197 : List Endpoint := [⟨areaIndex (4,7,8),true,(383241/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(159559/500000)⟩,
    ⟨areaIndex (4,7,9),true,(30933/250000)⟩,
    ⟨areaIndex (0,3,9),true,(66559/500000)⟩] ++ state196
theorem checked197 : replayFast facts clauses state196 steps197 = some state197 := by decide +kernel

def bounds : List Endpoint := state197

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage145Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed89 S ht hg hbox hs,
      seed88 S ht hg hbox hs,
      seed87 S ht hg hbox hs,
      seed86 S ht hg hbox hs,
      seed85 S ht hg hbox hs,
      seed84 S ht hg hbox hs,
      seed83 S ht hg hbox hs,
      seed82 S ht hg hbox hs,
      seed81 S ht hg hbox hs,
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
  have h112 := replayFast_sound hs S.domain.area_vars hc h111 checked111
  have h113 := replayFast_sound hs S.domain.area_vars hc h112 checked112
  have h114 := replayFast_sound hs S.domain.area_vars hc h113 checked113
  have h115 := replayFast_sound hs S.domain.area_vars hc h114 checked114
  have h116 := replayFast_sound hs S.domain.area_vars hc h115 checked115
  have h117 := replayFast_sound hs S.domain.area_vars hc h116 checked116
  have h118 := replayFast_sound hs S.domain.area_vars hc h117 checked117
  have h119 := replayFast_sound hs S.domain.area_vars hc h118 checked118
  have h120 := replayFast_sound hs S.domain.area_vars hc h119 checked119
  have h121 := replayFast_sound hs S.domain.area_vars hc h120 checked120
  have h122 := replayFast_sound hs S.domain.area_vars hc h121 checked121
  have h123 := replayFast_sound hs S.domain.area_vars hc h122 checked122
  have h124 := replayFast_sound hs S.domain.area_vars hc h123 checked123
  have h125 := replayFast_sound hs S.domain.area_vars hc h124 checked124
  have h126 := replayFast_sound hs S.domain.area_vars hc h125 checked125
  have h127 := replayFast_sound hs S.domain.area_vars hc h126 checked126
  have h128 := replayFast_sound hs S.domain.area_vars hc h127 checked127
  have h129 := replayFast_sound hs S.domain.area_vars hc h128 checked128
  have h130 := replayFast_sound hs S.domain.area_vars hc h129 checked129
  have h131 := replayFast_sound hs S.domain.area_vars hc h130 checked130
  have h132 := replayFast_sound hs S.domain.area_vars hc h131 checked131
  have h133 := replayFast_sound hs S.domain.area_vars hc h132 checked132
  have h134 := replayFast_sound hs S.domain.area_vars hc h133 checked133
  have h135 := replayFast_sound hs S.domain.area_vars hc h134 checked134
  have h136 := replayFast_sound hs S.domain.area_vars hc h135 checked135
  have h137 := replayFast_sound hs S.domain.area_vars hc h136 checked136
  have h138 := replayFast_sound hs S.domain.area_vars hc h137 checked137
  have h139 := replayFast_sound hs S.domain.area_vars hc h138 checked138
  have h140 := replayFast_sound hs S.domain.area_vars hc h139 checked139
  have h141 := replayFast_sound hs S.domain.area_vars hc h140 checked140
  have h142 := replayFast_sound hs S.domain.area_vars hc h141 checked141
  have h143 := replayFast_sound hs S.domain.area_vars hc h142 checked142
  have h144 := replayFast_sound hs S.domain.area_vars hc h143 checked143
  have h145 := replayFast_sound hs S.domain.area_vars hc h144 checked144
  have h146 := replayFast_sound hs S.domain.area_vars hc h145 checked145
  have h147 := replayFast_sound hs S.domain.area_vars hc h146 checked146
  have h148 := replayFast_sound hs S.domain.area_vars hc h147 checked147
  have h149 := replayFast_sound hs S.domain.area_vars hc h148 checked148
  have h150 := replayFast_sound hs S.domain.area_vars hc h149 checked149
  have h151 := replayFast_sound hs S.domain.area_vars hc h150 checked150
  have h152 := replayFast_sound hs S.domain.area_vars hc h151 checked151
  have h153 := replayFast_sound hs S.domain.area_vars hc h152 checked152
  have h154 := replayFast_sound hs S.domain.area_vars hc h153 checked153
  have h155 := replayFast_sound hs S.domain.area_vars hc h154 checked154
  have h156 := replayFast_sound hs S.domain.area_vars hc h155 checked155
  have h157 := replayFast_sound hs S.domain.area_vars hc h156 checked156
  have h158 := replayFast_sound hs S.domain.area_vars hc h157 checked157
  have h159 := replayFast_sound hs S.domain.area_vars hc h158 checked158
  have h160 := replayFast_sound hs S.domain.area_vars hc h159 checked159
  have h161 := replayFast_sound hs S.domain.area_vars hc h160 checked160
  have h162 := replayFast_sound hs S.domain.area_vars hc h161 checked161
  have h163 := replayFast_sound hs S.domain.area_vars hc h162 checked162
  have h164 := replayFast_sound hs S.domain.area_vars hc h163 checked163
  have h165 := replayFast_sound hs S.domain.area_vars hc h164 checked164
  have h166 := replayFast_sound hs S.domain.area_vars hc h165 checked165
  have h167 := replayFast_sound hs S.domain.area_vars hc h166 checked166
  have h168 := replayFast_sound hs S.domain.area_vars hc h167 checked167
  have h169 := replayFast_sound hs S.domain.area_vars hc h168 checked168
  have h170 := replayFast_sound hs S.domain.area_vars hc h169 checked169
  have h171 := replayFast_sound hs S.domain.area_vars hc h170 checked170
  have h172 := replayFast_sound hs S.domain.area_vars hc h171 checked171
  have h173 := replayFast_sound hs S.domain.area_vars hc h172 checked172
  have h174 := replayFast_sound hs S.domain.area_vars hc h173 checked173
  have h175 := replayFast_sound hs S.domain.area_vars hc h174 checked174
  have h176 := replayFast_sound hs S.domain.area_vars hc h175 checked175
  have h177 := replayFast_sound hs S.domain.area_vars hc h176 checked176
  have h178 := replayFast_sound hs S.domain.area_vars hc h177 checked177
  have h179 := replayFast_sound hs S.domain.area_vars hc h178 checked178
  have h180 := replayFast_sound hs S.domain.area_vars hc h179 checked179
  have h181 := replayFast_sound hs S.domain.area_vars hc h180 checked180
  have h182 := replayFast_sound hs S.domain.area_vars hc h181 checked181
  have h183 := replayFast_sound hs S.domain.area_vars hc h182 checked182
  have h184 := replayFast_sound hs S.domain.area_vars hc h183 checked183
  have h185 := replayFast_sound hs S.domain.area_vars hc h184 checked184
  have h186 := replayFast_sound hs S.domain.area_vars hc h185 checked185
  have h187 := replayFast_sound hs S.domain.area_vars hc h186 checked186
  have h188 := replayFast_sound hs S.domain.area_vars hc h187 checked187
  have h189 := replayFast_sound hs S.domain.area_vars hc h188 checked188
  have h190 := replayFast_sound hs S.domain.area_vars hc h189 checked189
  have h191 := replayFast_sound hs S.domain.area_vars hc h190 checked190
  have h192 := replayFast_sound hs S.domain.area_vars hc h191 checked191
  have h193 := replayFast_sound hs S.domain.area_vars hc h192 checked192
  have h194 := replayFast_sound hs S.domain.area_vars hc h193 checked193
  have h195 := replayFast_sound hs S.domain.area_vars hc h194 checked194
  have h196 := replayFast_sound hs S.domain.area_vars hc h195 checked195
  have h197 := replayFast_sound hs S.domain.area_vars hc h196 checked196
  have h198 := replayFast_sound hs S.domain.area_vars hc h197 checked197
  exact h198

theorem bound592 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(33159/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound683 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98309/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2798 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,9),true,(327443/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2952 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(62903/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3032 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(166509/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3130 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(70193/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3170 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(163193/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3187 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(72877/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(20873/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3212 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(17649/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(7521/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3237 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(62561/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(16821/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(86603/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3272 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(28207/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3292 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),true,(40587/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3294 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),true,(80171/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3302 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(160509/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3304 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(5946/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3316 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,6),true,(10867/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3317 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(121531/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3318 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),true,(15259/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3319 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(16557/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3342 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(187361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3347 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(101937/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3348 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(7651/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3351 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(14537/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3357 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(45359/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3360 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(378419/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3361 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(5069/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3362 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(396271/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3363 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(91859/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3367 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(30933/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3368 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(159559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound3370 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(383241/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Areas
