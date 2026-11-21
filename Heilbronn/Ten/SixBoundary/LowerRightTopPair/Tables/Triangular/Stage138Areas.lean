module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage137Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage138Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 138 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage138Areas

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
local notation "facts" => Context51.facts

theorem previous137 (hg : AllHold (SFact.Holds W) Context51.given) :
    AllHold (SFact.Holds W) Context50.given := by
  have hn : Context50.given.all (Context51.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(161152403/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (161152403/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound10 S ht (previous137 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(132517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound14 S ht (previous137 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(310083/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound18 S ht (previous137 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound20 S ht (previous137 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279483/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound26 S ht (previous137 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(310169/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound36 S ht (previous137 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(173847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound38 S ht (previous137 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(124083/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound44 S ht (previous137 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(170957/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound46 S ht (previous137 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(157807/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound54 S ht (previous137 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(160671/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound68 S ht (previous137 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(38401/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,9) true false [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12])] (38401/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(59319/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound76 S ht (previous137 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound83 S ht (previous137 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(68213/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound92 S ht (previous137 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(155253/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound94 S ht (previous137 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(450053/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (450053/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(68213/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound120 S ht (previous137 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (20805713407/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (32049300591/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93483/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound158 S ht (previous137 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(46547/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound160 S ht (previous137 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound197 S ht (previous137 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124831/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound206 S ht (previous137 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(255019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound211 S ht (previous137 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound217 S ht (previous137 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound221 S ht (previous137 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(31013/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound228 S ht (previous137 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound229 S ht (previous137 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given)
    (hbox : Box.Holds Stage138Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),false,(15143/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage137Areas.bound235 S ht (previous137 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),false,(15143/31250)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (6,7,8),true,(31013/200000)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,9),false,(255019/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124831/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(46547/500000)⟩,
    ⟨areaIndex (2,6,8),true,(93483/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩,
    ⟨areaIndex (1,7,8),true,(68213/200000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),false,(450053/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(155253/500000)⟩,
    ⟨areaIndex (1,3,8),true,(68213/200000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,4),false,(223341/250000)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(59319/500000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(38401/50000)⟩,
    ⟨areaIndex (0,7,9),true,(160671/500000)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(157807/500000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(170957/500000)⟩,
    ⟨areaIndex (0,4,6),true,(124083/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,8),true,(173847/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(310169/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279483/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(157807/500000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(310083/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(132517/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(161152403/250000000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,2,4,6)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,2,5,6)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (0,3,6,7)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (0,4,6,7)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,5,6,7)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,6,7,9)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (1,3,6,9)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def terms13 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation14 : Relation := .affine (1,2,6,9)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,4,8,9)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (4,6,8,9)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨1,0,3,4,8⟩
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,2,6,8)
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .affine (1,3,6,8)
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,6,7,8)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,6,7,8)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨7,0,4,5,8⟩
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,2,5,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,2,6,8)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨1,2,4,5,8⟩
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨2,1,4,5,8⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,2,3,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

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
    clause28]

def steps0 : List Step := [.regular ⟨.polynomial 0,[64,
    8,
    56],⟨areaIndex (0,4,9),false,(622051/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[78,
    66,
    75,
    70,
    79],⟨areaIndex (0,5,8),true,(3591/25000)⟩⟩,
    .regular ⟨.polynomial 2,[74,
    67,
    73,
    69,
    61],⟨areaIndex (0,3,4),true,(83691/500000)⟩⟩,
    .regular ⟨.polynomial 3,[0,
    20,
    75,
    24,
    25],⟨areaIndex (0,3,8),true,(8889/50000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    21,
    76,
    25,
    74],⟨areaIndex (3,4,7),true,(145153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[83,
    34,
    73,
    80,
    77,
    38,
    0],⟨areaIndex (3,6,7),true,(24909/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[70,
    14,
    62,
    69,
    78,
    1,
    23],⟨areaIndex (3,7,9),true,(30999/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[59,
    32,
    46,
    61,
    91,
    86,
    72],⟨areaIndex (0,4,6),true,(151103/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6),true,(151103/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(30999/250000)⟩,
    ⟨areaIndex (3,6,7),true,(24909/200000)⟩,
    ⟨areaIndex (3,4,7),true,(145153/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(8889/50000)⟩,
    ⟨areaIndex (0,3,4),true,(83691/500000)⟩,
    ⟨areaIndex (0,5,8),true,(3591/25000)⟩,
    ⟨areaIndex (0,4,9),false,(622051/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[60,
    33,
    47,
    62,
    91,
    85,
    6],⟨areaIndex (0,5,6),true,(129729/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[51,
    22,
    49,
    53,
    55,
    28,
    2],⟨areaIndex (3,6,9),true,(126619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[46,
    14,
    49,
    50,
    90,
    68,
    66],⟨areaIndex (0,6,9),true,(125879/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[31,
    19,
    27,
    30,
    5,
    24,
    15],⟨areaIndex (6,7,9),true,(3251/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[22,
    13,
    20,
    21,
    81,
    74,
    10],⟨areaIndex (0,5,9),true,(125617/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    88,
    42],⟨areaIndex (0,2,4),true,(337103/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[5,
    89,
    40],⟨areaIndex (0,2,5),true,(315729/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[88,
    76,
    9],⟨areaIndex (0,3,7),true,(62109/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,7),true,(62109/200000)⟩,
    ⟨areaIndex (0,2,5),true,(315729/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(337103/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(125617/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(3251/25000)⟩,
    ⟨areaIndex (0,6,9),true,(125879/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(126619/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(129729/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 7,[8,
    77,
    29],⟨areaIndex (0,4,7),true,(184467/500000)⟩⟩,
    .regular ⟨.polynomial 8,[8,
    78,
    23],⟨areaIndex (0,5,7),true,(315729/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[79,
    7,
    6],⟨areaIndex (0,7,9),true,(348919/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[67,
    57,
    9],⟨areaIndex (1,3,9),true,(312619/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[5,
    85,
    94,
    89,
    98],⟨areaIndex (0,5,8),true,(449/3125)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    86,
    17,
    4,
    80],⟨areaIndex (0,3,4),true,(21819/125000)⟩⟩,
    .regular ⟨.polynomial 3,[0,
    39,
    6,
    43,
    92],⟨areaIndex (3,4,7),true,(117/800)⟩⟩,
    .regular ⟨.polynomial 11,[6,
    44,
    88,
    0,
    33],⟨areaIndex (0,3,4),true,(36897/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,4),true,(36897/200000)⟩,
    ⟨areaIndex (3,4,7),true,(117/800)⟩,
    ⟨areaIndex (0,3,4),true,(21819/125000)⟩,
    ⟨areaIndex (0,5,8),true,(449/3125)⟩,
    ⟨areaIndex (1,3,9),true,(312619/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(348919/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(315729/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(184467/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 12,[4,
    32,
    59,
    43,
    39],⟨areaIndex (1,4,9),true,(56241/500000)⟩⟩,
    .support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [19,
    57] ⟨areaIndex (2,3,6),true,(9333/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[111,
    74,
    99,
    108,
    89,
    1,
    45],⟨areaIndex (4,6,9),true,(9581/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[105,
    56,
    19,
    102,
    11,
    60,
    4],⟨areaIndex (3,6,7),true,(62359/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[104,
    54,
    19,
    103,
    11,
    56,
    42],⟨areaIndex (4,6,7),true,(64143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[93,
    37,
    85,
    92,
    13,
    6,
    46],⟨areaIndex (3,7,9),true,(62083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[82,
    55,
    69,
    84,
    114,
    16,
    95],⟨areaIndex (0,4,6),true,(154559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[82,
    55,
    69,
    85,
    114,
    16,
    18],⟨areaIndex (0,5,6),true,(130731/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,6),true,(130731/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(154559/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(62083/500000)⟩,
    ⟨areaIndex (4,6,7),true,(64143/500000)⟩,
    ⟨areaIndex (3,6,7),true,(62359/500000)⟩,
    ⟨areaIndex (4,6,9),true,(9581/100000)⟩,
    ⟨areaIndex (2,3,6),true,(9333/100000)⟩,
    ⟨areaIndex (1,4,9),true,(56241/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[74,
    3,
    72,
    76,
    12,
    51,
    2],⟨areaIndex (3,6,9),true,(127781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[69,
    37,
    72,
    73,
    113,
    14,
    89],⟨areaIndex (0,6,9),true,(128961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[54,
    42,
    50,
    53,
    8,
    63,
    59],⟨areaIndex (2,6,9),true,(18629/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[55,
    43,
    51,
    54,
    7,
    6,
    39],⟨areaIndex (6,7,9),true,(130767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[46,
    37,
    44,
    45,
    105,
    18,
    15],⟨areaIndex (0,5,9),true,(25127/200000)⟩⟩,
    .regular ⟨.polynomial 4,[6,
    112,
    66],⟨areaIndex (0,2,4),true,(340559/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[6,
    113,
    64],⟨areaIndex (0,2,5),true,(316731/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[112,
    100,
    11],⟨areaIndex (0,3,7),true,(155359/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,7),true,(155359/500000)⟩,
    ⟨areaIndex (0,2,5),true,(316731/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(340559/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(25127/200000)⟩,
    ⟨areaIndex (6,7,9),true,(130767/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(18629/200000)⟩,
    ⟨areaIndex (0,6,9),true,(128961/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(127781/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 7,[9,
    101,
    11],⟨areaIndex (0,4,7),true,(75169/200000)⟩⟩,
    .regular ⟨.polynomial 8,[9,
    102,
    47],⟨areaIndex (0,5,7),true,(316731/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[103,
    8,
    6],⟨areaIndex (0,7,9),true,(44091/125000)⟩⟩,
    .regular ⟨.polynomial 14,[97,
    81,
    8],⟨areaIndex (1,2,9),true,(304783/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[92,
    82,
    11],⟨areaIndex (1,3,9),true,(313781/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[80,
    20,
    53],⟨areaIndex (1,4,8),true,(149241/500000)⟩⟩,
    .regular ⟨.polynomial 16,[54,
    19,
    48],⟨areaIndex (4,6,8),true,(28181/100000)⟩⟩,
    .regular ⟨.polynomial 17,[133,
    1,
    131,
    94,
    97],⟨areaIndex (0,1,8),true,(128721/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,8),true,(128721/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(28181/100000)⟩,
    ⟨areaIndex (1,4,8),true,(149241/500000)⟩,
    ⟨areaIndex (1,3,9),true,(313781/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(304783/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(44091/125000)⟩,
    ⟨areaIndex (0,5,7),true,(316731/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(75169/200000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 1,[9,
    113,
    122,
    117,
    126],⟨areaIndex (0,5,8),true,(144033/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[25,
    66,
    9,
    70,
    119],⟨areaIndex (3,4,7),true,(9227/62500)⟩⟩,
    .regular ⟨.polynomial 11,[9,
    71,
    115,
    0,
    60],⟨areaIndex (0,3,4),true,(37491/200000)⟩⟩,
    .regular ⟨.polynomial 18,[105,
    4,
    90,
    80,
    94],⟨areaIndex (2,6,8),true,(18701/200000)⟩⟩,
    .regular ⟨.polynomial 12,[7,
    60,
    87,
    71,
    67],⟨areaIndex (1,4,9),true,(28201/250000)⟩⟩,
    .support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [25,
    85] ⟨areaIndex (2,3,6),true,(93459/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[139,
    102,
    127,
    136,
    117,
    1,
    73],⟨areaIndex (4,6,9),true,(95857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[133,
    84,
    24,
    130,
    15,
    88,
    5],⟨areaIndex (3,6,7),true,(1249/10000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,6,7),true,(1249/10000)⟩,
    ⟨areaIndex (4,6,9),true,(95857/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(93459/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(28201/250000)⟩,
    ⟨areaIndex (2,6,8),true,(18701/200000)⟩,
    ⟨areaIndex (0,3,4),true,(37491/200000)⟩,
    ⟨areaIndex (3,4,7),true,(9227/62500)⟩,
    ⟨areaIndex (0,5,8),true,(144033/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[132,
    82,
    24,
    131,
    15,
    84,
    70],⟨areaIndex (4,6,7),true,(12917/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[121,
    65,
    113,
    120,
    17,
    7,
    74],⟨areaIndex (3,7,9),true,(24869/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[115,
    22,
    24,
    119,
    145,
    111,
    14],⟨areaIndex (1,2,6),true,(29661/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[114,
    88,
    103,
    0,
    106,
    90,
    80],⟨areaIndex (3,6,8),true,(155067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[115,
    89,
    104,
    1,
    97,
    83,
    71],⟨areaIndex (6,7,8),true,(155067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[113,
    9,
    100,
    2,
    145,
    23,
    126],⟨areaIndex (0,4,6),true,(77501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[113,
    27,
    100,
    3,
    145,
    23,
    25],⟨areaIndex (0,5,6),true,(65439/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[105,
    6,
    103,
    107,
    18,
    82,
    5],⟨areaIndex (3,6,9),true,(25637/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,9),true,(25637/200000)⟩,
    ⟨areaIndex (0,5,6),true,(65439/500000)⟩,
    ⟨areaIndex (0,4,6),true,(77501/500000)⟩,
    ⟨areaIndex (6,7,8),true,(155067/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(155067/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(29661/250000)⟩,
    ⟨areaIndex (3,7,9),true,(24869/200000)⟩,
    ⟨areaIndex (4,6,7),true,(12917/100000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[100,
    3,
    103,
    104,
    144,
    21,
    120],⟨areaIndex (0,6,9),true,(129387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[85,
    73,
    81,
    84,
    151,
    149,
    17],⟨areaIndex (0,1,9),true,(2651/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[86,
    74,
    82,
    85,
    12,
    95,
    14],⟨areaIndex (2,6,9),true,(93171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[87,
    75,
    83,
    86,
    11,
    10,
    6],⟨areaIndex (6,7,9),true,(65521/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[78,
    69,
    76,
    77,
    137,
    26,
    19],⟨areaIndex (0,5,9),true,(125797/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    144,
    98],⟨areaIndex (0,2,4),true,(170501/500000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    145,
    96],⟨areaIndex (0,2,5),true,(158439/500000)⟩⟩,
    .regular ⟨.polynomial 19,[146,
    131,
    19],⟨areaIndex (0,2,8),true,(55901/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,8),true,(55901/200000)⟩,
    ⟨areaIndex (0,2,5),true,(158439/500000)⟩,
    ⟨areaIndex (0,2,4),true,(170501/500000)⟩,
    ⟨areaIndex (0,5,9),true,(125797/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(65521/500000)⟩,
    ⟨areaIndex (2,6,9),true,(93171/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(2651/20000)⟩,
    ⟨areaIndex (0,6,9),true,(129387/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 6,[145,
    133,
    16],⟨areaIndex (0,3,7),true,(3109/10000)⟩⟩,
    .regular ⟨.polynomial 7,[11,
    134,
    16],⟨areaIndex (0,4,7),true,(94293/250000)⟩⟩,
    .regular ⟨.polynomial 8,[11,
    135,
    80],⟨areaIndex (0,5,7),true,(158439/500000)⟩⟩,
    .regular ⟨.polynomial 9,[136,
    10,
    7],⟨areaIndex (0,7,9),true,(353429/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[17,
    114,
    9],⟨areaIndex (1,2,9),true,(60963/200000)⟩⟩,
    .regular ⟨.polynomial 20,[125,
    116,
    17],⟨areaIndex (1,3,8),true,(341067/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[126,
    116,
    14],⟨areaIndex (1,3,9),true,(62837/200000)⟩⟩,
    .regular ⟨.polynomial 15,[114,
    26,
    87],⟨areaIndex (1,4,8),true,(74701/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,4,8),true,(74701/250000)⟩,
    ⟨areaIndex (1,3,9),true,(62837/200000)⟩,
    ⟨areaIndex (1,3,8),true,(341067/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(60963/200000)⟩,
    ⟨areaIndex (0,7,9),true,(353429/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(158439/500000)⟩,
    ⟨areaIndex (0,4,7),true,(94293/250000)⟩,
    ⟨areaIndex (0,3,7),true,(3109/10000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 21,[120,
    119,
    19],⟨areaIndex (1,7,8),true,(341067/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[89,
    26,
    83],⟨areaIndex (4,6,8),true,(281857/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[168,
    2,
    166,
    4,
    132],⟨areaIndex (0,1,8),true,(64411/500000)⟩⟩,
    .regular ⟨.polynomial 1,[12,
    148,
    11,
    152,
    161],⟨areaIndex (0,5,8),true,(144087/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[33,
    101,
    11,
    105,
    154],⟨areaIndex (3,4,7),true,(148097/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[11,
    106,
    150,
    0,
    95],⟨areaIndex (0,3,4),true,(2939/15625)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    4,
    125,
    115,
    129],⟨areaIndex (2,6,8),true,(93521/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[8,
    95,
    122,
    106,
    102],⟨areaIndex (1,4,9),true,(28229/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,4,9),true,(28229/250000)⟩,
    ⟨areaIndex (2,6,8),true,(93521/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(2939/15625)⟩,
    ⟨areaIndex (3,4,7),true,(148097/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(144087/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(64411/500000)⟩,
    ⟨areaIndex (4,6,8),true,(281857/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(341067/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [32,
    120] ⟨areaIndex (2,3,6),true,(23399/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[174,
    137,
    162,
    171,
    152,
    1,
    108],⟨areaIndex (4,6,9),true,(95873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[168,
    119,
    28,
    165,
    17,
    123,
    5],⟨areaIndex (3,6,7),true,(7811/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[167,
    117,
    28,
    166,
    17,
    119,
    105],⟨areaIndex (4,6,7),true,(6467/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[156,
    100,
    148,
    155,
    19,
    7,
    109],⟨areaIndex (3,7,9),true,(124419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[150,
    25,
    28,
    154,
    180,
    146,
    16],⟨areaIndex (1,2,6),true,(14831/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[149,
    123,
    138,
    0,
    16,
    125,
    115],⟨areaIndex (3,6,8),true,(38767/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[150,
    124,
    139,
    1,
    14,
    118,
    106],⟨areaIndex (6,7,8),true,(38767/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (6,7,8),true,(38767/250000)⟩,
    ⟨areaIndex (3,6,8),true,(38767/250000)⟩,
    ⟨areaIndex (1,2,6),true,(14831/125000)⟩,
    ⟨areaIndex (3,7,9),true,(124419/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(6467/50000)⟩,
    ⟨areaIndex (3,6,7),true,(7811/62500)⟩,
    ⟨areaIndex (4,6,9),true,(95873/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(23399/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[148,
    9,
    135,
    2,
    180,
    26,
    161],⟨areaIndex (0,4,6),true,(7753/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[148,
    30,
    135,
    3,
    180,
    26,
    28],⟨areaIndex (0,5,6),true,(8183/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[140,
    6,
    138,
    142,
    19,
    117,
    5],⟨areaIndex (3,6,9),true,(128293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[135,
    3,
    138,
    139,
    33,
    23,
    155],⟨areaIndex (0,6,9),true,(129471/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[120,
    108,
    116,
    119,
    186,
    184,
    17],⟨areaIndex (0,1,9),true,(16571/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[121,
    109,
    117,
    120,
    12,
    130,
    14],⟨areaIndex (2,6,9),true,(93199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[122,
    110,
    118,
    121,
    11,
    10,
    6],⟨areaIndex (6,7,9),true,(65561/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[113,
    104,
    111,
    112,
    172,
    28,
    19],⟨areaIndex (0,5,9),true,(125821/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,9),true,(125821/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(65561/500000)⟩,
    ⟨areaIndex (2,6,9),true,(93199/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(16571/125000)⟩,
    ⟨areaIndex (0,6,9),true,(129471/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(128293/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(8183/62500)⟩,
    ⟨areaIndex (0,4,6),true,(7753/50000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 4,[7,
    179,
    133],⟨areaIndex (0,2,4),true,(17053/50000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    180,
    131],⟨areaIndex (0,2,5),true,(4952/15625)⟩⟩,
    .regular ⟨.polynomial 19,[181,
    166,
    19],⟨areaIndex (0,2,8),true,(279521/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[180,
    168,
    16],⟨areaIndex (0,3,7),true,(4859/15625)⟩⟩,
    .regular ⟨.polynomial 7,[11,
    169,
    16],⟨areaIndex (0,4,7),true,(1887/5000)⟩⟩,
    .regular ⟨.polynomial 8,[11,
    170,
    115],⟨areaIndex (0,5,7),true,(4952/15625)⟩⟩,
    .regular ⟨.polynomial 9,[171,
    10,
    7],⟨areaIndex (0,7,9),true,(353593/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[17,
    149,
    9],⟨areaIndex (1,2,9),true,(304847/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,2,9),true,(304847/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(353593/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(4952/15625)⟩,
    ⟨areaIndex (0,4,7),true,(1887/5000)⟩,
    ⟨areaIndex (0,3,7),true,(4859/15625)⟩,
    ⟨areaIndex (0,2,8),true,(279521/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(4952/15625)⟩,
    ⟨areaIndex (0,2,4),true,(17053/50000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 20,[160,
    151,
    17],⟨areaIndex (1,3,8),true,(85267/250000)⟩⟩,
    .regular ⟨.polynomial 10,[161,
    151,
    14],⟨areaIndex (1,3,9),true,(314293/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[149,
    26,
    122],⟨areaIndex (1,4,8),true,(74729/250000)⟩⟩,
    .regular ⟨.polynomial 21,[155,
    154,
    19],⟨areaIndex (1,7,8),true,(85267/250000)⟩⟩,
    .regular ⟨.polynomial 16,[124,
    26,
    118],⟨areaIndex (4,6,8),true,(281873/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[203,
    2,
    201,
    4,
    167],⟨areaIndex (0,1,8),true,(128857/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[12,
    183,
    11,
    187,
    196],⟨areaIndex (0,5,8),true,(72053/500000)⟩⟩,
    .regular ⟨.polynomial 3,[33,
    136,
    11,
    140,
    189],⟨areaIndex (3,4,7),true,(37053/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,7),true,(37053/250000)⟩,
    ⟨areaIndex (0,5,8),true,(72053/500000)⟩,
    ⟨areaIndex (0,1,8),true,(128857/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(281873/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(85267/250000)⟩,
    ⟨areaIndex (1,4,8),true,(74729/250000)⟩,
    ⟨areaIndex (1,3,9),true,(314293/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(85267/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 11,[11,
    141,
    185,
    0,
    130],⟨areaIndex (0,3,4),true,(188219/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    4,
    160,
    150,
    164],⟨areaIndex (2,6,8),true,(11691/125000)⟩⟩,
    .regular ⟨.polynomial 12,[8,
    130,
    157,
    141,
    137],⟨areaIndex (1,4,9),true,(56473/500000)⟩⟩,
    .support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [32,
    155] ⟨areaIndex (2,3,6),true,(93653/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[209,
    172,
    197,
    206,
    187,
    1,
    143],⟨areaIndex (4,6,9),true,(95877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[203,
    154,
    28,
    200,
    17,
    158,
    5],⟨areaIndex (3,6,7),true,(62499/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[202,
    152,
    28,
    201,
    17,
    154,
    140],⟨areaIndex (4,6,7),true,(129369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[191,
    135,
    183,
    190,
    19,
    7,
    144],⟨areaIndex (3,7,9),true,(124441/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,7,9),true,(124441/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(129369/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(62499/500000)⟩,
    ⟨areaIndex (4,6,9),true,(95877/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(93653/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(56473/500000)⟩,
    ⟨areaIndex (2,6,8),true,(11691/125000)⟩,
    ⟨areaIndex (0,3,4),true,(188219/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[185,
    25,
    28,
    189,
    215,
    181,
    16],⟨areaIndex (1,2,6),true,(29663/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[184,
    158,
    173,
    0,
    16,
    160,
    150],⟨areaIndex (3,6,8),true,(155069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[185,
    159,
    174,
    1,
    14,
    153,
    141],⟨areaIndex (6,7,8),true,(155069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[183,
    9,
    170,
    2,
    215,
    26,
    196],⟨areaIndex (0,4,6),true,(38767/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[183,
    30,
    170,
    3,
    215,
    26,
    28],⟨areaIndex (0,5,6),true,(6547/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[175,
    6,
    173,
    177,
    19,
    152,
    5],⟨areaIndex (3,6,9),true,(64159/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[170,
    3,
    173,
    174,
    33,
    23,
    190],⟨areaIndex (0,6,9),true,(129493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[155,
    143,
    151,
    154,
    221,
    219,
    17],⟨areaIndex (0,1,9),true,(66287/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,9),true,(66287/500000)⟩,
    ⟨areaIndex (0,6,9),true,(129493/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(64159/500000)⟩,
    ⟨areaIndex (0,5,6),true,(6547/50000)⟩,
    ⟨areaIndex (0,4,6),true,(38767/250000)⟩,
    ⟨areaIndex (6,7,8),true,(155069/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(155069/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(29663/250000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[156,
    144,
    152,
    155,
    12,
    165,
    14],⟨areaIndex (2,6,9),true,(9321/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[157,
    145,
    153,
    156,
    11,
    10,
    6],⟨areaIndex (6,7,9),true,(131141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[148,
    139,
    146,
    147,
    207,
    28,
    19],⟨areaIndex (0,5,9),true,(125829/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    214,
    168],⟨areaIndex (0,2,4),true,(85267/250000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    215,
    166],⟨areaIndex (0,2,5),true,(15847/50000)⟩⟩,
    .regular ⟨.polynomial 19,[216,
    201,
    19],⟨areaIndex (0,2,8),true,(34941/125000)⟩⟩,
    .regular ⟨.polynomial 6,[215,
    203,
    16],⟨areaIndex (0,3,7),true,(155499/500000)⟩⟩,
    .regular ⟨.polynomial 7,[11,
    204,
    16],⟨areaIndex (0,4,7),true,(377437/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,7),true,(377437/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(155499/500000)⟩,
    ⟨areaIndex (0,2,8),true,(34941/125000)⟩,
    ⟨areaIndex (0,2,5),true,(15847/50000)⟩,
    ⟨areaIndex (0,2,4),true,(85267/250000)⟩,
    ⟨areaIndex (0,5,9),true,(125829/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(131141/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(9321/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 8,[11,
    205,
    150],⟨areaIndex (0,5,7),true,(15847/50000)⟩⟩,
    .regular ⟨.polynomial 22,[206,
    205,
    14],⟨areaIndex (0,7,8),true,(341069/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[207,
    11,
    8],⟨areaIndex (0,7,9),true,(176817/500000)⟩⟩,
    .regular ⟨.polynomial 14,[18,
    185,
    10],⟨areaIndex (1,2,9),true,(152431/500000)⟩⟩,
    .regular ⟨.polynomial 20,[196,
    187,
    18],⟨areaIndex (1,3,8),true,(341069/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[197,
    187,
    15],⟨areaIndex (1,3,9),true,(157159/500000)⟩⟩,
    .regular ⟨.polynomial 15,[185,
    27,
    158],⟨areaIndex (1,4,8),true,(149473/500000)⟩⟩,
    .regular ⟨.polynomial 21,[191,
    190,
    20],⟨areaIndex (1,7,8),true,(341069/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,8),true,(341069/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(149473/500000)⟩,
    ⟨areaIndex (1,3,9),true,(157159/500000)⟩,
    ⟨areaIndex (1,3,8),true,(341069/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(152431/500000)⟩,
    ⟨areaIndex (0,7,9),true,(176817/500000)⟩,
    ⟨areaIndex (0,7,8),true,(341069/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(15847/50000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 16,[160,
    27,
    154],⟨areaIndex (4,6,8),true,(281877/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[239,
    2,
    237,
    4,
    203],⟨areaIndex (0,1,8),true,(128867/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[13,
    219,
    12,
    223,
    232],⟨areaIndex (0,5,8),true,(144111/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[34,
    172,
    12,
    176,
    225],⟨areaIndex (3,4,7),true,(148237/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    177,
    221,
    0,
    166],⟨areaIndex (0,3,4),true,(188241/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[12,
    168,
    11,
    171,
    223],⟨areaIndex (5,7,8),true,(68881/500000)⟩⟩,
    .regular ⟨.polynomial 18,[29,
    5,
    197,
    187,
    201],⟨areaIndex (2,6,8),true,(93531/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[9,
    167,
    194,
    178,
    174],⟨areaIndex (1,4,9),true,(112953/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,4,9),true,(112953/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(93531/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(68881/500000)⟩,
    ⟨areaIndex (0,3,4),true,(188241/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(148237/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(144111/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(128867/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(281877/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [34,
    192] ⟨areaIndex (2,3,6),true,(93669/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[246,
    209,
    234,
    243,
    224,
    1,
    180],⟨areaIndex (4,6,9),true,(47939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[240,
    191,
    30,
    237,
    19,
    195,
    6],⟨areaIndex (3,6,7),true,(31251/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[239,
    189,
    30,
    238,
    19,
    191,
    177],⟨areaIndex (4,6,7),true,(64687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[228,
    172,
    220,
    227,
    21,
    8,
    181],⟨areaIndex (3,7,9),true,(124447/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[222,
    27,
    30,
    226,
    252,
    218,
    17],⟨areaIndex (1,2,6),true,(59327/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[221,
    195,
    210,
    0,
    17,
    197,
    187],⟨areaIndex (3,6,8),true,(15507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[222,
    196,
    211,
    1,
    15,
    190,
    178],⟨areaIndex (6,7,8),true,(15507/100000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8),true,(15507/100000)⟩,
    ⟨areaIndex (3,6,8),true,(15507/100000)⟩,
    ⟨areaIndex (1,2,6),true,(59327/500000)⟩,
    ⟨areaIndex (3,7,9),true,(124447/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(64687/500000)⟩,
    ⟨areaIndex (3,6,7),true,(31251/250000)⟩,
    ⟨areaIndex (4,6,9),true,(47939/500000)⟩,
    ⟨areaIndex (2,3,6),true,(93669/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[220,
    9,
    207,
    2,
    252,
    28,
    233],⟨areaIndex (0,4,6),true,(15507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[220,
    32,
    207,
    3,
    252,
    28,
    30],⟨areaIndex (0,5,6),true,(130943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[212,
    6,
    210,
    214,
    20,
    189,
    5],⟨areaIndex (3,6,9),true,(32081/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[207,
    3,
    210,
    211,
    35,
    24,
    227],⟨areaIndex (0,6,9),true,(129499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[192,
    180,
    188,
    191,
    258,
    256,
    18],⟨areaIndex (0,1,9),true,(4143/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[193,
    181,
    189,
    192,
    12,
    202,
    14],⟨areaIndex (2,6,9),true,(46607/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[194,
    182,
    190,
    193,
    192,
    188,
    16],⟨areaIndex (5,7,9),true,(12623/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[195,
    183,
    191,
    194,
    12,
    11,
    7],⟨areaIndex (6,7,9),true,(65573/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (6,7,9),true,(65573/500000)⟩,
    ⟨areaIndex (5,7,9),true,(12623/125000)⟩,
    ⟨areaIndex (2,6,9),true,(46607/500000)⟩,
    ⟨areaIndex (0,1,9),true,(4143/31250)⟩,
    ⟨areaIndex (0,6,9),true,(129499/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(32081/250000)⟩,
    ⟨areaIndex (0,5,6),true,(130943/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(15507/100000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[186,
    177,
    184,
    185,
    245,
    31,
    21],⟨areaIndex (0,5,9),true,(125831/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[8,
    252,
    206],⟨areaIndex (0,2,4),true,(34107/100000)⟩⟩,
    .regular ⟨.polynomial 5,[8,
    253,
    204],⟨areaIndex (0,2,5),true,(316943/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[254,
    239,
    20],⟨areaIndex (0,2,8),true,(279531/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[253,
    241,
    17],⟨areaIndex (0,3,7),true,(77751/250000)⟩⟩,
    .regular ⟨.polynomial 7,[12,
    242,
    17],⟨areaIndex (0,4,7),true,(94361/250000)⟩⟩,
    .regular ⟨.polynomial 8,[12,
    243,
    188],⟨areaIndex (0,5,7),true,(316943/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[244,
    11,
    7],⟨areaIndex (0,7,9),true,(70729/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,7,9),true,(70729/200000)⟩,
    ⟨areaIndex (0,5,7),true,(316943/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(94361/250000)⟩,
    ⟨areaIndex (0,3,7),true,(77751/250000)⟩,
    ⟨areaIndex (0,2,8),true,(279531/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(316943/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(34107/100000)⟩,
    ⟨areaIndex (0,5,9),true,(125831/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 24,[225,
    18,
    210],⟨areaIndex (1,2,5),true,(152327/500000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    224,
    26],⟨areaIndex (1,2,8),true,(61037/200000)⟩⟩,
    .regular ⟨.polynomial 14,[20,
    224,
    12],⟨areaIndex (1,2,9),true,(76217/250000)⟩⟩,
    .regular ⟨.polynomial 20,[235,
    226,
    20],⟨areaIndex (1,3,8),true,(34107/100000)⟩⟩,
    .regular ⟨.polynomial 10,[236,
    226,
    17],⟨areaIndex (1,3,9),true,(78581/250000)⟩⟩,
    .regular ⟨.polynomial 15,[224,
    29,
    197],⟨areaIndex (1,4,8),true,(298953/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[230,
    229,
    22],⟨areaIndex (1,7,8),true,(34107/100000)⟩⟩,
    .regular ⟨.polynomial 16,[199,
    29,
    193],⟨areaIndex (4,6,8),true,(140939/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,8),true,(140939/500000)⟩,
    ⟨areaIndex (1,7,8),true,(34107/100000)⟩,
    ⟨areaIndex (1,4,8),true,(298953/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(78581/250000)⟩,
    ⟨areaIndex (1,3,8),true,(34107/100000)⟩,
    ⟨areaIndex (1,2,9),true,(76217/250000)⟩,
    ⟨areaIndex (1,2,8),true,(61037/200000)⟩,
    ⟨areaIndex (1,2,5),true,(152327/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 1,[13,
    257,
    12,
    261,
    270],⟨areaIndex (0,5,8),true,(144113/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[36,
    210,
    12,
    214,
    263],⟨areaIndex (3,4,7),true,(74121/500000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    215,
    259,
    0,
    204],⟨areaIndex (0,3,4),true,(94123/500000)⟩⟩,
    .regular ⟨.polynomial 26,[10,
    5,
    9,
    240,
    250],⟨areaIndex (1,5,8),true,(20533/125000)⟩⟩,
    .regular ⟨.polynomial 18,[30,
    4,
    235,
    225,
    239],⟨areaIndex (2,6,8),true,(93533/1000000)⟩⟩,
    .support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [34,
    229] ⟨areaIndex (2,3,6),true,(46837/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,7,true⟩,[276,
    227,
    29,
    273,
    17,
    231,
    4],⟨areaIndex (3,6,7),true,(25001/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[263,
    207,
    255,
    262,
    18,
    5,
    216],⟨areaIndex (3,7,9),true,(3889/31250)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,7,9),true,(3889/31250)⟩,
    ⟨areaIndex (3,6,7),true,(25001/200000)⟩,
    ⟨areaIndex (2,3,6),true,(46837/500000)⟩,
    ⟨areaIndex (2,6,8),true,(93533/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(20533/125000)⟩,
    ⟨areaIndex (0,3,4),true,(94123/500000)⟩,
    ⟨areaIndex (3,4,7),true,(74121/500000)⟩,
    ⟨areaIndex (0,5,8),true,(144113/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[257,
    24,
    28,
    261,
    287,
    253,
    13],⟨areaIndex (1,2,6),true,(23731/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[252,
    27,
    239,
    0,
    284,
    22,
    24],⟨areaIndex (0,5,6),true,(2046/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[244,
    38,
    242,
    246,
    13,
    221,
    2],⟨areaIndex (3,6,9),true,(5133/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[239,
    35,
    242,
    243,
    30,
    19,
    259],⟨areaIndex (0,6,9),true,(259/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[224,
    212,
    220,
    223,
    253,
    249,
    8],⟨areaIndex (1,5,9),true,(13889/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[225,
    213,
    221,
    224,
    7,
    234,
    8],⟨areaIndex (2,6,9),true,(18643/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[226,
    214,
    222,
    225,
    7,
    42,
    38],⟨areaIndex (6,7,9),true,(131147/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[217,
    208,
    215,
    216,
    276,
    24,
    14],⟨areaIndex (0,5,9),true,(15729/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,5,9),true,(15729/125000)⟩,
    ⟨areaIndex (6,7,9),true,(131147/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(18643/200000)⟩,
    ⟨areaIndex (1,5,9),true,(13889/100000)⟩,
    ⟨areaIndex (0,6,9),true,(259/2000)⟩,
    ⟨areaIndex (3,6,9),true,(5133/40000)⟩,
    ⟨areaIndex (0,5,6),true,(2046/15625)⟩,
    ⟨areaIndex (1,2,6),true,(23731/200000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 5,[6,
    283,
    234],⟨areaIndex (0,2,5),true,(19809/62500)⟩⟩,
    .regular ⟨.polynomial 6,[282,
    270,
    10],⟨areaIndex (0,3,7),true,(62201/200000)⟩⟩,
    .regular ⟨.polynomial 9,[271,
    6,
    3],⟨areaIndex (0,7,9),true,(353647/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[252,
    10,
    237],⟨areaIndex (1,2,5),true,(60931/200000)⟩⟩,
    .regular ⟨.polynomial 25,[11,
    251,
    15],⟨areaIndex (1,2,8),true,(76297/250000)⟩⟩,
    .regular ⟨.polynomial 10,[261,
    251,
    10],⟨areaIndex (1,3,9),true,(12573/40000)⟩⟩,
    .regular ⟨.polynomial 3,[19,
    231,
    4,
    235,
    236],⟨areaIndex (0,3,8),true,(36313/200000)⟩⟩,
    .regular ⟨.polynomial 27,[3,
    242,
    2,
    245,
    270],⟨areaIndex (2,5,8),true,(77953/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,8),true,(77953/500000)⟩,
    ⟨areaIndex (0,3,8),true,(36313/200000)⟩,
    ⟨areaIndex (1,3,9),true,(12573/40000)⟩,
    ⟨areaIndex (1,2,8),true,(76297/250000)⟩,
    ⟨areaIndex (1,2,5),true,(60931/200000)⟩,
    ⟨areaIndex (0,7,9),true,(353647/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(62201/200000)⟩,
    ⟨areaIndex (0,2,5),true,(19809/62500)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 12,[2,
    224,
    251,
    235,
    231],⟨areaIndex (1,4,9),true,(22591/200000)⟩⟩,
    .support 13 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [18,
    249] ⟨areaIndex (2,3,6),true,(3747/40000)⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[269,
    12,
    256,
    17,
    301,
    9,
    10],⟨areaIndex (0,5,6),true,(26189/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[255,
    51,
    258,
    259,
    46,
    8,
    275],⟨areaIndex (0,6,9),true,(129501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[240,
    228,
    236,
    239,
    254,
    250,
    4],⟨areaIndex (2,5,9),true,(104221/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[294,
    296,
    3],⟨areaIndex (0,2,3),true,(11187/40000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    297,
    248],⟨areaIndex (0,2,5),true,(63389/200000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    284,
    229],⟨areaIndex (0,5,7),true,(63389/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,7),true,(63389/200000)⟩,
    ⟨areaIndex (0,2,5),true,(63389/200000)⟩,
    ⟨areaIndex (0,2,3),true,(11187/40000)⟩,
    ⟨areaIndex (2,5,9),true,(104221/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(129501/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(26189/200000)⟩,
    ⟨areaIndex (2,3,6),true,(3747/40000)⟩,
    ⟨areaIndex (1,4,9),true,(22591/200000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 9,[285,
    4,
    17],⟨areaIndex (0,7,9),true,(22103/62500)⟩⟩,
    .regular ⟨.polynomial 15,[260,
    8,
    233],⟨areaIndex (1,4,8),true,(59791/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,4,8),true,(59791/200000)⟩,
    ⟨areaIndex (0,7,9),true,(22103/62500)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def bounds : List Endpoint := state28

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage138Coordinates.final_holds S ht hg
  have hs := Context51.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed87 S ht hg hbox hs,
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
  exact h29

theorem bound10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (4,6,9),false,(255019/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound237 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (7,8,9),false,(15143/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,4,9),false,(622051/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound545 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (4,6,7),true,(64687/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound555 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (3,6,8),true,(15507/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound562 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,1,9),true,(4143/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (5,7,9),true,(12623/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound571 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,2,4),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound576 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,4,7),true,(94361/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound585 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,3,8),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound589 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,7,8),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound596 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,3,4),true,(94123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound615 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (3,7,9),true,(3889/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound617 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,2,6),true,(23731/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound623 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,5,9),true,(13889/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound626 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,5,9),true,(15729/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound631 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,3,7),true,(62201/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound635 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,2,5),true,(60931/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound638 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,3,9),true,(12573/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound641 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,3,8),true,(36313/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound651 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,5,6),true,(26189/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound653 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (2,5,9),true,(104221/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound654 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,2,3),true,(11187/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound655 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,2,5),true,(63389/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound657 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,5,7),true,(63389/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound658 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (0,7,9),true,(22103/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound659 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context51.given) :
    (⟨areaIndex (1,4,8),true,(59791/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage138Areas
