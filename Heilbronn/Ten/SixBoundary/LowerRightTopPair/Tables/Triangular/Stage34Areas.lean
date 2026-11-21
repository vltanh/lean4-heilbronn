module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 34 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Areas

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
local notation "facts" => Context12.facts

theorem previous33 (hg : AllHold (SFact.Holds W) Context12.given) :
    AllHold (SFact.Holds W) Context11.given := by
  have hn : Context11.given.all (Context12.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(96023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1132 S ht (previous33 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(357347/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1094 S ht (previous33 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(67141/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound989 S ht (previous33 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(415803/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1097 S ht (previous33 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(419739545847/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (419739545847/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(173267/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound993 S ht (previous33 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(174023/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (174023/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(174992699433/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (174992699433/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(356969/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1188 S ht (previous33 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(62807362511/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (62807362511/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(171347/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1088 S ht (previous33 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(435057446559/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (435057446559/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(165199/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1139 S ht (previous33 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(725053557867/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (725053557867/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(29941/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound976 S ht (previous33 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),false,(8041776853/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,6) false false [((1),[5,6]),
    ((-1),[0,6])] (8041776853/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(31803921411/40000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (31803921411/40000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(84193/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound983 S ht (previous33 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(3128288461/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (3128288461/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(64549/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1164 S ht (previous33 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(95677/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1173 S ht (previous33 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(46827125667/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (46827125667/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(143151/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (143151/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(143151/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (143151/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(5341/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1122 S ht (previous33 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(143151/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (143151/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(331707/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1176 S ht (previous33 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(37671/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1106 S ht (previous33 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(58538079633/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (58538079633/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(173389/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1177 S ht (previous33 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(172598214537/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (172598214537/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(325230777423/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (325230777423/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(88807/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (88807/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(204281/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1179 S ht (previous33 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(446559/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (446559/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(160509/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1110 S ht (previous33 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(806903/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (806903/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(40352744139/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (40352744139/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(12673/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1181 S ht (previous33 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(375483/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1182 S ht (previous33 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(147929/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound284 S ht (previous33 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(190239405543/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (190239405543/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(6071/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound331 S ht (previous33 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(89859813453/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (89859813453/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(47761/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1134 S ht (previous33 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(235406688123/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (235406688123/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(27624109487/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (27624109487/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(134871/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1186 S ht (previous33 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(12237/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1092 S ht (previous33 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(67469/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1161 S ht (previous33 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(71413/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound1014 S ht (previous33 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(2721683819/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (2721683819/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(616439361/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,6,8) true false [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10])] (616439361/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(6071/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound333 S ht (previous33 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(29831/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage33Areas.bound334 S ht (previous33 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage34Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(29831/250000)⟩,
    ⟨areaIndex (5,6,9),true,(6071/50000)⟩,
    ⟨areaIndex (5,6,8),false,(616439361/1000000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),false,(2721683819/5000000000)⟩,
    ⟨areaIndex (4,6,8),true,(71413/250000)⟩,
    ⟨areaIndex (4,6,7),true,(67469/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(12237/125000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(134871/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(27624109487/50000000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(235406688123/500000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(47761/500000)⟩,
    ⟨areaIndex (2,7,8),false,(89859813453/250000000000)⟩,
    ⟨areaIndex (2,5,9),true,(6071/50000)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(190239405543/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(147929/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(375483/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(12673/31250)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),false,(40352744139/100000000000)⟩,
    ⟨areaIndex (1,4,8),false,(806903/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(160509/500000)⟩,
    ⟨areaIndex (1,4,7),false,(446559/500000)⟩,
    ⟨areaIndex (1,4,7),true,(204281/500000)⟩,
    ⟨areaIndex (1,4,6),false,(88807/250000)⟩,
    ⟨areaIndex (1,3,9),false,(325230777423/500000000000)⟩,
    ⟨areaIndex (1,3,8),false,(172598214537/250000000000)⟩,
    ⟨areaIndex (1,3,8),true,(173389/500000)⟩,
    ⟨areaIndex (1,3,7),false,(58538079633/125000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(37671/100000)⟩,
    ⟨areaIndex (1,2,9),true,(331707/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(143151/200000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(5341/40000)⟩,
    ⟨areaIndex (1,2,5),false,(143151/200000)⟩,
    ⟨areaIndex (1,2,4),false,(143151/200000)⟩,
    ⟨areaIndex (1,2,3),false,(46827125667/100000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(95677/250000)⟩,
    ⟨areaIndex (0,6,9),true,(64549/500000)⟩,
    ⟨areaIndex (0,6,8),false,(3128288461/10000000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(84193/500000)⟩,
    ⟨areaIndex (0,5,8),false,(31803921411/40000000000)⟩,
    ⟨areaIndex (0,5,6),false,(8041776853/20000000000)⟩,
    ⟨areaIndex (0,5,6),true,(29941/200000)⟩,
    ⟨areaIndex (0,4,8),false,(725053557867/1000000000000)⟩,
    ⟨areaIndex (0,4,8),true,(165199/500000)⟩,
    ⟨areaIndex (0,4,7),false,(435057446559/500000000000)⟩,
    ⟨areaIndex (0,4,6),true,(171347/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(62807362511/100000000000)⟩,
    ⟨areaIndex (0,3,9),true,(356969/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(174992699433/250000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(174023/200000)⟩,
    ⟨areaIndex (0,3,5),true,(173267/500000)⟩,
    ⟨areaIndex (0,3,4),false,(419739545847/500000000000)⟩,
    ⟨areaIndex (0,3,4),true,(415803/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(67141/200000)⟩,
    ⟨areaIndex (0,2,4),true,(357347/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(96023/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .fan (2,5,8) 9
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (5,6,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .fan (5,7,8) 9
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,1,5,6,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨6,0,1,5,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,0,3,8,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨7,1,2,3,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨7,2,3,5,8⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def terms17 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,2,4,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,2,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,3,4,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,3,5,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,3,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (0,4,8,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,5,8,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,6,7,8)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,2,5,6)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,2,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,3,4,6)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,3,6,8)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,4,6,7)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (1,4,6,8)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (1,4,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (1,6,7,8)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .affine (1,6,7,9)
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .affine (2,5,8,9)
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .affine (4,6,8,9)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (5,6,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (5,7,8,9)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨2,1,3,5,7⟩
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause45 : Clause := [(relation45.index facts true).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel)

def relation46 : Relation := .affine (3,5,8,9)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .affine (0,2,6,9)
def clause48 : Clause := [(relation48.index facts false).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel)

def terms49 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause49 : Clause := [(terms49.index facts).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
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
    clause49]

def steps0 : List Step := [.regular ⟨.polynomial 0,[67,
    6,
    58],⟨areaIndex (0,4,9),false,(269527/500000)⟩⟩,
    .regular ⟨.polynomial 1,[64,
    3,
    59],⟨areaIndex (0,5,8),true,(177193/500000)⟩⟩,
    .regular ⟨.polynomial 2,[26,
    4,
    23],⟨areaIndex (2,5,8),true,(15371/50000)⟩⟩,
    .regular ⟨.polynomial 3,[7,
    4,
    5],⟨areaIndex (5,6,8),true,(15371/50000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    4,
    6],⟨areaIndex (5,7,8),true,(76331/250000)⟩⟩,
    .regular ⟨.polynomial 5,[91,
    13,
    75,
    43,
    49],⟨areaIndex (0,6,8),true,(29911/250000)⟩⟩,
    .regular ⟨.polynomial 5,[92,
    14,
    76,
    44,
    67],⟨areaIndex (1,4,6),true,(135859/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[94,
    1,
    93,
    5,
    72],⟨areaIndex (0,1,8),true,(109639/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,8),true,(109639/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(135859/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(29911/250000)⟩,
    ⟨areaIndex (5,7,8),true,(76331/250000)⟩,
    ⟨areaIndex (5,6,8),true,(15371/50000)⟩,
    ⟨areaIndex (2,5,8),true,(15371/50000)⟩,
    ⟨areaIndex (0,5,8),true,(177193/500000)⟩,
    ⟨areaIndex (0,4,9),false,(269527/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[94,
    4,
    74,
    46,
    69],⟨areaIndex (1,5,6),true,(135897/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[89,
    24,
    68,
    41,
    32],⟨areaIndex (0,3,7),true,(61541/500000)⟩⟩,
    .regular ⟨.polynomial 9,[89,
    25,
    0,
    30,
    84],⟨areaIndex (3,4,7),true,(104303/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[90,
    17,
    79,
    29,
    30],⟨areaIndex (0,4,9),true,(147397/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[65,
    1,
    55,
    44,
    60],⟨areaIndex (2,4,7),true,(101849/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[66,
    28,
    50,
    45,
    36],⟨areaIndex (1,3,7),true,(128989/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[67,
    29,
    51,
    46,
    62],⟨areaIndex (2,7,8),true,(99003/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[69,
    23,
    53,
    43,
    59],⟨areaIndex (2,6,8),true,(3293/25000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,6,8),true,(3293/25000)⟩,
    ⟨areaIndex (2,7,8),true,(99003/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(128989/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(101849/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(147397/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(104303/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(61541/500000)⟩,
    ⟨areaIndex (1,5,6),true,(135897/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 14,[66,
    22,
    57,
    34,
    35],⟨areaIndex (1,4,9),true,(68911/500000)⟩⟩,
    .regular ⟨.polynomial 15,[51,
    32,
    49,
    37,
    47],⟨areaIndex (3,4,7),true,(104353/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[50,
    13,
    43,
    33,
    41],⟨areaIndex (3,5,7),true,(5153/50000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [70,
    64] ⟨areaIndex (1,2,3),true,(24159/200000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [28,
    39] ⟨areaIndex (3,4,6),true,(77093/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [48,
    40] ⟨areaIndex (2,3,4),true,(37649/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    39] ⟨areaIndex (3,5,6),true,(70697/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [20,
    40] ⟨areaIndex (2,3,5),true,(70697/500000)⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,5),true,(70697/500000)⟩,
    ⟨areaIndex (3,5,6),true,(70697/500000)⟩,
    ⟨areaIndex (2,3,4),true,(37649/250000)⟩,
    ⟨areaIndex (3,4,6),true,(77093/500000)⟩,
    ⟨areaIndex (1,2,3),true,(24159/200000)⟩,
    ⟨areaIndex (3,5,7),true,(5153/50000)⟩,
    ⟨areaIndex (3,4,7),true,(104353/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(68911/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[102,
    3,
    94,
    99,
    104,
    56,
    11],⟨areaIndex (2,6,7),true,(4699/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[101,
    2,
    91,
    100,
    13,
    43,
    35],⟨areaIndex (4,6,9),true,(101839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[98,
    42,
    86,
    101,
    115,
    6,
    77],⟨areaIndex (1,2,6),true,(67029/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[99,
    43,
    87,
    102,
    112,
    13,
    63],⟨areaIndex (1,6,7),true,(5689/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[97,
    37,
    90,
    98,
    101,
    46,
    42],⟨areaIndex (3,6,9),true,(1349/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[96,
    35,
    87,
    17,
    115,
    22,
    67],⟨areaIndex (1,6,9),true,(98497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[86,
    58,
    23,
    3,
    77,
    61,
    50],⟨areaIndex (3,6,8),true,(160811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[86,
    57,
    22,
    4,
    74,
    18,
    42],⟨areaIndex (4,6,7),true,(135681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,7),true,(135681/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160811/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(98497/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(1349/10000)⟩,
    ⟨areaIndex (1,6,7),true,(5689/40000)⟩,
    ⟨areaIndex (1,2,6),true,(67029/500000)⟩,
    ⟨areaIndex (4,6,9),true,(101839/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(4699/50000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[87,
    58,
    23,
    5,
    69,
    17,
    27],⟨areaIndex (6,7,8),true,(88737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[88,
    59,
    24,
    6,
    69,
    55,
    36],⟨areaIndex (6,7,9),true,(34089/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[86,
    18,
    72,
    7,
    122,
    117,
    102],⟨areaIndex (0,4,6),true,(171811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[87,
    19,
    73,
    8,
    122,
    117,
    33],⟨areaIndex (0,5,6),true,(173491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[82,
    5,
    74,
    85,
    120,
    109,
    94],⟨areaIndex (0,6,9),true,(64631/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[79,
    5,
    9,
    30,
    84,
    57,
    52],⟨areaIndex (3,6,8),true,(161173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[78,
    44,
    73,
    21,
    24,
    20,
    53],⟨areaIndex (3,7,9),true,(12307/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[58,
    45,
    52,
    57,
    116,
    110,
    37],⟨areaIndex (0,5,9),true,(24339/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,9),true,(24339/125000)⟩,
    ⟨areaIndex (3,7,9),true,(12307/125000)⟩,
    ⟨areaIndex (3,6,8),true,(161173/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(64631/500000)⟩,
    ⟨areaIndex (0,5,6),true,(173491/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(171811/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(34089/250000)⟩,
    ⟨areaIndex (6,7,8),true,(88737/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[59,
    46,
    53,
    58,
    16,
    69,
    37],⟨areaIndex (2,5,9),true,(144913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[60,
    47,
    54,
    59,
    74,
    69,
    25],⟨areaIndex (2,6,9),true,(12581/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[61,
    48,
    55,
    60,
    19,
    54,
    38],⟨areaIndex (5,6,9),true,(144913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[62,
    49,
    56,
    61,
    24,
    54,
    38],⟨areaIndex (5,7,9),true,(136927/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[51,
    45,
    50,
    18,
    31,
    19,
    29],⟨areaIndex (2,7,9),true,(12033/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[50,
    46,
    47,
    2,
    132,
    131,
    37],⟨areaIndex (0,1,9),true,(96911/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[11,
    127,
    74],⟨areaIndex (0,2,4),true,(357811/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[11,
    128,
    73],⟨areaIndex (0,2,5),true,(359491/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,5),true,(359491/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(357811/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(96911/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12033/125000)⟩,
    ⟨areaIndex (5,7,9),true,(136927/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(144913/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(12581/125000)⟩,
    ⟨areaIndex (2,5,9),true,(144913/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 24,[13,
    123,
    27],⟨areaIndex (0,3,4),true,(418997/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[13,
    124,
    26],⟨areaIndex (0,3,5),true,(81577/200000)⟩⟩,
    .regular ⟨.polynomial 26,[125,
    13,
    21],⟨areaIndex (0,3,9),true,(178581/500000)⟩⟩,
    .regular ⟨.polynomial 27,[109,
    39,
    57],⟨areaIndex (0,4,8),true,(333397/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[110,
    12,
    54],⟨areaIndex (0,5,8),true,(47589/125000)⟩⟩,
    .regular ⟨.polynomial 29,[115,
    47,
    20],⟨areaIndex (0,7,8),true,(195059/500000)⟩⟩,
    .regular ⟨.polynomial 30,[45,
    27,
    80],⟨areaIndex (1,2,5),true,(72591/200000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    13],⟨areaIndex (1,2,9),true,(333203/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,2,9),true,(333203/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(72591/200000)⟩,
    ⟨areaIndex (0,7,8),true,(195059/500000)⟩,
    ⟨areaIndex (0,5,8),true,(47589/125000)⟩,
    ⟨areaIndex (0,4,8),true,(333397/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(178581/500000)⟩,
    ⟨areaIndex (0,3,5),true,(81577/200000)⟩,
    ⟨areaIndex (0,3,4),true,(418997/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 32,[49,
    105,
    35],⟨areaIndex (1,3,4),true,(76609/200000)⟩⟩,
    .regular ⟨.polynomial 33,[106,
    95,
    19],⟨areaIndex (1,3,8),true,(347173/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    30,
    26],⟨areaIndex (1,4,7),true,(82753/200000)⟩⟩,
    .regular ⟨.polynomial 35,[103,
    97,
    66],⟨areaIndex (1,4,8),false,(161313/200000)⟩⟩,
    .regular ⟨.polynomial 36,[95,
    43,
    66],⟨areaIndex (1,4,8),true,(161911/500000)⟩⟩,
    .regular ⟨.polynomial 37,[33,
    99,
    28],⟨areaIndex (1,7,8),true,(412699/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[34,
    32,
    28],⟨areaIndex (1,7,9),true,(188539/500000)⟩⟩,
    .regular ⟨.polynomial 39,[84,
    22,
    65],⟨areaIndex (2,5,8),true,(330913/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,8),true,(330913/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(188539/500000)⟩,
    ⟨areaIndex (1,7,8),true,(412699/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(161911/500000)⟩,
    ⟨areaIndex (1,4,8),false,(161313/200000)⟩,
    ⟨areaIndex (1,4,7),true,(82753/200000)⟩,
    ⟨areaIndex (1,3,8),true,(347173/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(76609/200000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 40,[70,
    38,
    65],⟨areaIndex (4,6,8),true,(287839/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[67,
    22,
    66],⟨areaIndex (5,6,8),true,(330913/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[68,
    22,
    66],⟨areaIndex (5,7,8),true,(322927/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[153,
    2,
    32,
    105,
    111],⟨areaIndex (0,6,8),true,(60169/500000)⟩⟩,
    .regular ⟨.polynomial 5,[154,
    3,
    33,
    106,
    129],⟨areaIndex (1,4,6),true,(17081/125000)⟩⟩,
    .regular ⟨.polynomial 6,[156,
    1,
    155,
    16,
    134],⟨areaIndex (0,1,8),true,(7243/62500)⟩⟩,
    .regular ⟨.polynomial 7,[156,
    4,
    34,
    108,
    131],⟨areaIndex (1,5,6),true,(2343/15625)⟩⟩,
    .regular ⟨.polynomial 8,[151,
    86,
    17,
    103,
    94],⟨areaIndex (0,3,7),true,(1/8)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,7),true,(1/8)⟩,
    ⟨areaIndex (1,5,6),true,(2343/15625)⟩,
    ⟨areaIndex (0,1,8),true,(7243/62500)⟩,
    ⟨areaIndex (1,4,6),true,(17081/125000)⟩,
    ⟨areaIndex (0,6,8),true,(60169/500000)⟩,
    ⟨areaIndex (5,7,8),true,(322927/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(330913/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(287839/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 9,[23,
    87,
    0,
    92,
    146],⟨areaIndex (3,4,7),true,(26373/250000)⟩⟩,
    .regular ⟨.polynomial 10,[24,
    79,
    21,
    91,
    92],⟨areaIndex (0,4,9),true,(7431/50000)⟩⟩,
    .regular ⟨.polynomial 11,[127,
    1,
    15,
    106,
    122],⟨areaIndex (2,4,7),true,(51559/500000)⟩⟩,
    .regular ⟨.polynomial 43,[20,
    107,
    128,
    51,
    132],⟨areaIndex (2,5,7),true,(20033/200000)⟩⟩,
    .regular ⟨.polynomial 12,[129,
    91,
    14,
    108,
    99],⟨areaIndex (1,3,7),true,(65421/500000)⟩⟩,
    .regular ⟨.polynomial 12,[130,
    92,
    15,
    109,
    125],⟨areaIndex (2,7,8),true,(50213/500000)⟩⟩,
    .regular ⟨.polynomial 13,[51,
    13,
    116,
    106,
    122],⟨areaIndex (2,6,8),true,(66487/500000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    85,
    18,
    97,
    98],⟨areaIndex (1,4,9),true,(139627/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,4,9),true,(139627/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(66487/500000)⟩,
    ⟨areaIndex (2,7,8),true,(50213/500000)⟩,
    ⟨areaIndex (1,3,7),true,(65421/500000)⟩,
    ⟨areaIndex (2,5,7),true,(20033/200000)⟩,
    ⟨areaIndex (2,4,7),true,(51559/500000)⟩,
    ⟨areaIndex (0,4,9),true,(7431/50000)⟩,
    ⟨areaIndex (3,4,7),true,(26373/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 16,[112,
    13,
    4,
    95,
    103],⟨areaIndex (3,5,7),true,(109469/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [25,
    126] ⟨areaIndex (1,2,3),true,(6067/50000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [17,
    101] ⟨areaIndex (3,4,6),true,(155367/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [17,
    100] ⟨areaIndex (3,5,6),true,(152199/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [20,
    101] ⟨areaIndex (2,3,5),true,(152199/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[163,
    2,
    50,
    160,
    165,
    117,
    10],⟨areaIndex (2,6,7),true,(2353/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[162,
    2,
    50,
    161,
    12,
    104,
    96],⟨areaIndex (4,6,9),true,(12841/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[159,
    58,
    50,
    162,
    176,
    5,
    31],⟨areaIndex (1,2,6),true,(134399/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,6),true,(134399/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(12841/125000)⟩,
    ⟨areaIndex (2,6,7),true,(2353/25000)⟩,
    ⟨areaIndex (2,3,5),true,(152199/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(152199/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155367/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(6067/50000)⟩,
    ⟨areaIndex (3,5,7),true,(109469/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[160,
    59,
    51,
    163,
    173,
    11,
    25],⟨areaIndex (1,6,7),true,(35713/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[158,
    57,
    151,
    54,
    38,
    107,
    50],⟨areaIndex (3,6,9),true,(135269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[154,
    92,
    148,
    50,
    176,
    19,
    128],⟨areaIndex (1,6,9),true,(99661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[146,
    117,
    20,
    3,
    32,
    16,
    102],⟨areaIndex (4,6,7),true,(136797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[147,
    118,
    21,
    4,
    30,
    14,
    25],⟨areaIndex (6,7,8),true,(9139/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[148,
    119,
    22,
    5,
    30,
    48,
    49],⟨areaIndex (6,7,9),true,(70193/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[146,
    15,
    132,
    6,
    182,
    47,
    42],⟨areaIndex (0,4,6),true,(172547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[147,
    16,
    133,
    7,
    182,
    47,
    42],⟨areaIndex (0,5,6),true,(3633/20000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6),true,(3633/20000)⟩,
    ⟨areaIndex (0,4,6),true,(172547/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(70193/500000)⟩,
    ⟨areaIndex (6,7,8),true,(9139/50000)⟩,
    ⟨areaIndex (4,6,7),true,(136797/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(99661/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135269/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(35713/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[142,
    58,
    134,
    145,
    50,
    45,
    154],⟨areaIndex (0,6,9),true,(129497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[139,
    5,
    8,
    28,
    39,
    117,
    112],⟨areaIndex (3,6,8),true,(161681/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[38,
    104,
    133,
    18,
    21,
    25,
    113],⟨areaIndex (3,7,9),true,(98803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[118,
    105,
    112,
    117,
    49,
    170,
    46],⟨areaIndex (0,5,9),true,(212031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[119,
    106,
    113,
    118,
    15,
    129,
    36],⟨areaIndex (2,5,9),true,(18961/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[120,
    107,
    114,
    119,
    134,
    129,
    22],⟨areaIndex (2,6,9),true,(3153/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[121,
    108,
    115,
    120,
    18,
    114,
    36],⟨areaIndex (5,6,9),true,(18961/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[122,
    109,
    116,
    121,
    22,
    114,
    36],⟨areaIndex (5,7,9),true,(14167/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,9),true,(14167/100000)⟩,
    ⟨areaIndex (5,6,9),true,(18961/125000)⟩,
    ⟨areaIndex (2,6,9),true,(3153/31250)⟩,
    ⟨areaIndex (2,5,9),true,(18961/125000)⟩,
    ⟨areaIndex (0,5,9),true,(212031/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(98803/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(161681/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(129497/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[111,
    105,
    110,
    17,
    29,
    18,
    26],⟨areaIndex (2,7,9),true,(96847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[110,
    106,
    107,
    2,
    192,
    191,
    35],⟨areaIndex (0,1,9),true,(12329/125000)⟩⟩,
    .regular ⟨.polynomial 22,[11,
    187,
    134],⟨areaIndex (0,2,4),true,(358547/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[11,
    188,
    133],⟨areaIndex (0,2,5),true,(7353/20000)⟩⟩,
    .regular ⟨.polynomial 24,[13,
    183,
    25],⟨areaIndex (0,3,4),true,(210457/500000)⟩⟩,
    .regular ⟨.polynomial 25,[13,
    184,
    25],⟨areaIndex (0,3,5),true,(426849/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[185,
    13,
    20],⟨areaIndex (0,3,9),true,(178883/500000)⟩⟩,
    .regular ⟨.polynomial 27,[169,
    37,
    117],⟨areaIndex (0,4,8),true,(16731/50000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,8),true,(16731/50000)⟩,
    ⟨areaIndex (0,3,9),true,(178883/500000)⟩,
    ⟨areaIndex (0,3,5),true,(426849/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(210457/500000)⟩,
    ⟨areaIndex (0,2,5),true,(7353/20000)⟩,
    ⟨areaIndex (0,2,4),true,(358547/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(12329/125000)⟩,
    ⟨areaIndex (2,7,9),true,(96847/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 28,[170,
    12,
    114],⟨areaIndex (0,5,8),true,(398031/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[175,
    45,
    20],⟨areaIndex (0,7,8),true,(198059/500000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    26,
    140],⟨areaIndex (1,2,5),true,(377351/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    24,
    13],⟨areaIndex (1,2,9),true,(83739/250000)⟩⟩,
    .regular ⟨.polynomial 33,[165,
    154,
    18],⟨areaIndex (1,3,8),true,(347681/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[48,
    28,
    25],⟨areaIndex (1,4,7),true,(416297/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[29,
    156,
    25],⟨areaIndex (1,7,8),true,(52329/125000)⟩⟩,
    .regular ⟨.polynomial 38,[30,
    28,
    25],⟨areaIndex (1,7,9),true,(382899/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,7,9),true,(382899/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(52329/125000)⟩,
    ⟨areaIndex (1,4,7),true,(416297/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(347681/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(83739/250000)⟩,
    ⟨areaIndex (1,2,5),true,(377351/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(198059/500000)⟩,
    ⟨areaIndex (0,5,8),true,(398031/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 39,[141,
    19,
    122],⟨areaIndex (2,5,8),true,(42211/125000)⟩⟩,
    .regular ⟨.polynomial 40,[127,
    34,
    122],⟨areaIndex (4,6,8),true,(36091/125000)⟩⟩,
    .regular ⟨.polynomial 41,[124,
    19,
    123],⟨areaIndex (5,6,8),true,(42211/125000)⟩⟩,
    .regular ⟨.polynomial 42,[125,
    19,
    123],⟨areaIndex (5,7,8),true,(32767/100000)⟩⟩,
    .regular ⟨.polynomial 5,[210,
    2,
    29,
    162,
    168],⟨areaIndex (0,6,8),true,(120763/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[211,
    3,
    30,
    163,
    186],⟨areaIndex (1,4,6),true,(137131/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[213,
    1,
    212,
    13,
    191],⟨areaIndex (0,1,8),true,(14999/125000)⟩⟩,
    .regular ⟨.polynomial 7,[213,
    4,
    31,
    165,
    188],⟨areaIndex (1,5,6),true,(19299/125000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,5,6),true,(19299/125000)⟩,
    ⟨areaIndex (0,1,8),true,(14999/125000)⟩,
    ⟨areaIndex (1,4,6),true,(137131/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(120763/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(32767/100000)⟩,
    ⟨areaIndex (5,6,8),true,(42211/125000)⟩,
    ⟨areaIndex (4,6,8),true,(36091/125000)⟩,
    ⟨areaIndex (2,5,8),true,(42211/125000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 8,[208,
    143,
    14,
    160,
    151],⟨areaIndex (0,3,7),true,(15819/125000)⟩⟩,
    .regular ⟨.polynomial 44,[18,
    139,
    29,
    147,
    128],⟨areaIndex (3,5,9),true,(98303/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[21,
    145,
    1,
    150,
    204],⟨areaIndex (3,4,7),true,(21273/200000)⟩⟩,
    .regular ⟨.polynomial 10,[22,
    137,
    19,
    149,
    150],⟨areaIndex (0,4,9),true,(149241/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[185,
    1,
    14,
    164,
    180],⟨areaIndex (2,4,7),true,(51897/500000)⟩⟩,
    .regular ⟨.polynomial 43,[18,
    165,
    186,
    48,
    190],⟨areaIndex (2,5,7),true,(10517/100000)⟩⟩,
    .regular ⟨.polynomial 12,[187,
    149,
    15,
    166,
    157],⟨areaIndex (1,3,7),true,(132377/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[188,
    150,
    16,
    167,
    183],⟨areaIndex (2,7,8),true,(25401/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,7,8),true,(25401/250000)⟩,
    ⟨areaIndex (1,3,7),true,(132377/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(10517/100000)⟩,
    ⟨areaIndex (2,4,7),true,(51897/500000)⟩,
    ⟨areaIndex (0,4,9),true,(149241/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(21273/200000)⟩,
    ⟨areaIndex (3,5,9),true,(98303/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(15819/125000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 45,[48,
    13,
    174,
    162,
    175],⟨areaIndex (2,6,8),true,(133903/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[169,
    13,
    3,
    152,
    160],⟨areaIndex (3,5,7),true,(111991/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [22,
    183] ⟨areaIndex (1,2,3),true,(60989/500000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [17,
    158] ⟨areaIndex (3,4,6),true,(155847/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [17,
    157] ⟨areaIndex (3,5,6),true,(31063/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [20,
    158] ⟨areaIndex (2,3,5),true,(31063/200000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[218,
    1,
    46,
    217,
    222,
    174,
    8],⟨areaIndex (2,6,7),true,(943/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[219,
    2,
    47,
    218,
    11,
    161,
    153],⟨areaIndex (4,6,9),true,(51519/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,9),true,(51519/500000)⟩,
    ⟨areaIndex (2,6,7),true,(943/10000)⟩,
    ⟨areaIndex (2,3,5),true,(31063/200000)⟩,
    ⟨areaIndex (3,5,6),true,(31063/200000)⟩,
    ⟨areaIndex (3,4,6),true,(155847/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(60989/500000)⟩,
    ⟨areaIndex (3,5,7),true,(111991/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(133903/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[216,
    54,
    47,
    219,
    233,
    5,
    28],⟨areaIndex (1,2,6),true,(134801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[217,
    55,
    48,
    220,
    230,
    10,
    25],⟨areaIndex (1,6,7),true,(36011/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[215,
    54,
    208,
    51,
    35,
    164,
    47],⟨areaIndex (3,6,9),true,(4243/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[211,
    149,
    205,
    47,
    233,
    19,
    185],⟨areaIndex (1,6,9),true,(5009/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[212,
    150,
    206,
    48,
    19,
    10,
    163],⟨areaIndex (3,7,9),true,(19829/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[204,
    175,
    21,
    4,
    31,
    16,
    160],⟨areaIndex (4,6,7),true,(27467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[205,
    176,
    22,
    5,
    31,
    14,
    26],⟨areaIndex (6,7,8),true,(46343/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[206,
    177,
    23,
    6,
    31,
    46,
    47],⟨areaIndex (6,7,9),true,(17807/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (6,7,9),true,(17807/125000)⟩,
    ⟨areaIndex (6,7,8),true,(46343/250000)⟩,
    ⟨areaIndex (4,6,7),true,(27467/200000)⟩,
    ⟨areaIndex (3,7,9),true,(19829/200000)⟩,
    ⟨areaIndex (1,6,9),true,(5009/50000)⟩,
    ⟨areaIndex (3,6,9),true,(4243/31250)⟩,
    ⟨areaIndex (1,6,7),true,(36011/250000)⟩,
    ⟨areaIndex (1,2,6),true,(134801/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[204,
    15,
    190,
    7,
    240,
    45,
    40],⟨areaIndex (0,4,6),true,(10813/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[205,
    16,
    191,
    8,
    240,
    45,
    40],⟨areaIndex (0,5,6),true,(186133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[200,
    56,
    192,
    203,
    48,
    43,
    212],⟨areaIndex (0,6,9),true,(2031/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[197,
    5,
    9,
    29,
    38,
    175,
    170],⟨areaIndex (3,6,8),true,(2027/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[175,
    162,
    169,
    174,
    46,
    227,
    43],⟨areaIndex (0,5,9),true,(109599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[176,
    163,
    170,
    175,
    15,
    186,
    36],⟨areaIndex (2,5,9),true,(76821/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[177,
    164,
    171,
    176,
    191,
    186,
    21],⟨areaIndex (2,6,9),true,(101079/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[178,
    165,
    172,
    177,
    18,
    171,
    36],⟨areaIndex (5,6,9),true,(76821/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,6,9),true,(76821/500000)⟩,
    ⟨areaIndex (2,6,9),true,(101079/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(76821/500000)⟩,
    ⟨areaIndex (0,5,9),true,(109599/500000)⟩,
    ⟨areaIndex (3,6,8),true,(2027/12500)⟩,
    ⟨areaIndex (0,6,9),true,(2031/15625)⟩,
    ⟨areaIndex (0,5,6),true,(186133/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(10813/62500)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[179,
    166,
    173,
    178,
    22,
    171,
    36],⟨areaIndex (5,7,9),true,(28621/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[166,
    162,
    163,
    1,
    248,
    247,
    34],⟨areaIndex (0,1,9),true,(99727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[167,
    163,
    164,
    2,
    28,
    19,
    26],⟨areaIndex (2,7,9),true,(611/6250)⟩⟩,
    .regular ⟨.polynomial 22,[10,
    244,
    191],⟨areaIndex (0,2,4),true,(11219/31250)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    245,
    190],⟨areaIndex (0,2,5),true,(372133/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    240,
    25],⟨areaIndex (0,3,4),true,(84371/200000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    241,
    25],⟨areaIndex (0,3,5),true,(27153/62500)⟩⟩,
    .regular ⟨.polynomial 26,[242,
    12,
    20],⟨areaIndex (0,3,9),true,(8969/25000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,9),true,(8969/25000)⟩,
    ⟨areaIndex (0,3,5),true,(27153/62500)⟩,
    ⟨areaIndex (0,3,4),true,(84371/200000)⟩,
    ⟨areaIndex (0,2,5),true,(372133/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(11219/31250)⟩,
    ⟨areaIndex (2,7,9),true,(611/6250)⟩,
    ⟨areaIndex (0,1,9),true,(99727/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(28621/200000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 27,[226,
    36,
    174],⟨areaIndex (0,4,8),true,(335241/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[227,
    12,
    171],⟨areaIndex (0,5,8),true,(202599/500000)⟩⟩,
    .regular ⟨.polynomial 29,[232,
    45,
    19],⟨areaIndex (0,7,8),true,(79827/200000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    26,
    197],⟨areaIndex (1,2,5),true,(382193/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    24,
    13],⟨areaIndex (1,2,9),true,(16803/50000)⟩⟩,
    .regular ⟨.polynomial 33,[222,
    211,
    17],⟨areaIndex (1,3,8),true,(1088/3125)⟩⟩,
    .regular ⟨.polynomial 34,[48,
    28,
    24],⟨areaIndex (1,4,7),true,(41851/100000)⟩⟩,
    .regular ⟨.polynomial 37,[29,
    213,
    24],⟨areaIndex (1,7,8),true,(26401/62500)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,7,8),true,(26401/62500)⟩,
    ⟨areaIndex (1,4,7),true,(41851/100000)⟩,
    ⟨areaIndex (1,3,8),true,(1088/3125)⟩,
    ⟨areaIndex (1,2,9),true,(16803/50000)⟩,
    ⟨areaIndex (1,2,5),true,(382193/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(79827/200000)⟩,
    ⟨areaIndex (0,5,8),true,(202599/500000)⟩,
    ⟨areaIndex (0,4,8),true,(335241/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 38,[30,
    28,
    24],⟨areaIndex (1,7,9),true,(9667/25000)⟩⟩,
    .regular ⟨.polynomial 39,[198,
    19,
    179],⟨areaIndex (2,5,8),true,(169821/500000)⟩⟩,
    .regular ⟨.polynomial 46,[191,
    48,
    180],⟨areaIndex (3,5,8),true,(284303/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[185,
    35,
    180],⟨areaIndex (4,6,8),true,(144519/500000)⟩⟩,
    .regular ⟨.polynomial 41,[182,
    20,
    181],⟨areaIndex (5,6,8),true,(169821/500000)⟩⟩,
    .regular ⟨.polynomial 42,[183,
    20,
    181],⟨areaIndex (5,7,8),true,(65821/200000)⟩⟩,
    .regular ⟨.polynomial 5,[268,
    2,
    29,
    220,
    226],⟨areaIndex (0,6,8),true,(24193/200000)⟩⟩,
    .regular ⟨.polynomial 5,[269,
    3,
    30,
    221,
    244],⟨areaIndex (1,4,6),true,(1717/12500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,4,6),true,(1717/12500)⟩,
    ⟨areaIndex (0,6,8),true,(24193/200000)⟩,
    ⟨areaIndex (5,7,8),true,(65821/200000)⟩,
    ⟨areaIndex (5,6,8),true,(169821/500000)⟩,
    ⟨areaIndex (4,6,8),true,(144519/500000)⟩,
    ⟨areaIndex (3,5,8),true,(284303/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(169821/500000)⟩,
    ⟨areaIndex (1,7,9),true,(9667/25000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 6,[271,
    1,
    270,
    14,
    249],⟨areaIndex (0,1,8),true,(121697/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[271,
    4,
    31,
    223,
    224],⟨areaIndex (0,6,8),true,(60587/500000)⟩⟩,
    .regular ⟨.polynomial 7,[272,
    5,
    32,
    224,
    247],⟨areaIndex (1,5,6),true,(78153/500000)⟩⟩,
    .regular ⟨.polynomial 8,[267,
    202,
    16,
    219,
    210],⟨areaIndex (0,3,7),true,(127333/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    198,
    31,
    206,
    187],⟨areaIndex (3,5,9),true,(99711/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    204,
    1,
    209,
    263],⟨areaIndex (3,4,7),true,(53401/500000)⟩⟩,
    .regular ⟨.polynomial 10,[24,
    196,
    21,
    208,
    209],⟨areaIndex (0,4,9),true,(149549/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[244,
    1,
    16,
    223,
    239],⟨areaIndex (2,4,7),true,(104321/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,7),true,(104321/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(149549/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(53401/500000)⟩,
    ⟨areaIndex (3,5,9),true,(99711/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(127333/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(78153/500000)⟩,
    ⟨areaIndex (0,6,8),true,(60587/500000)⟩,
    ⟨areaIndex (0,1,8),true,(121697/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 43,[20,
    224,
    245,
    50,
    249],⟨areaIndex (2,5,7),true,(427/4000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    208,
    19,
    225,
    241],⟨areaIndex (2,3,8),true,(23341/250000)⟩⟩,
    .regular ⟨.polynomial 12,[247,
    209,
    18,
    226,
    217],⟨areaIndex (1,3,7),true,(33339/250000)⟩⟩,
    .regular ⟨.polynomial 12,[248,
    210,
    19,
    227,
    243],⟨areaIndex (2,7,8),true,(20471/200000)⟩⟩,
    .regular ⟨.polynomial 45,[51,
    15,
    234,
    222,
    235],⟨areaIndex (2,6,8),true,(134893/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[229,
    15,
    4,
    212,
    220],⟨areaIndex (3,5,7),true,(112771/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [25,
    243] ⟨areaIndex (1,2,3),true,(6119/50000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [19,
    218] ⟨areaIndex (3,4,6),true,(78007/500000)⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,6),true,(78007/500000)⟩,
    ⟨areaIndex (1,2,3),true,(6119/50000)⟩,
    ⟨areaIndex (3,5,7),true,(112771/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(134893/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(20471/200000)⟩,
    ⟨areaIndex (1,3,7),true,(33339/250000)⟩,
    ⟨areaIndex (2,3,8),true,(23341/250000)⟩,
    ⟨areaIndex (2,5,7),true,(427/4000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    217] ⟨areaIndex (3,5,6),true,(78107/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    218] ⟨areaIndex (2,3,5),true,(78107/500000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[278,
    1,
    48,
    277,
    282,
    234,
    9],⟨areaIndex (2,6,7),true,(94469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[279,
    2,
    49,
    278,
    12,
    221,
    213],⟨areaIndex (4,6,9),true,(6447/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[276,
    57,
    49,
    279,
    293,
    5,
    31],⟨areaIndex (1,2,6),true,(13507/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[277,
    58,
    50,
    280,
    290,
    10,
    28],⟨areaIndex (1,6,7),true,(144837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[275,
    56,
    268,
    53,
    38,
    224,
    57],⟨areaIndex (3,6,9),true,(17021/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[271,
    209,
    265,
    50,
    293,
    20,
    245],⟨areaIndex (1,6,9),true,(25101/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,6,9),true,(25101/250000)⟩,
    ⟨areaIndex (3,6,9),true,(17021/125000)⟩,
    ⟨areaIndex (1,6,7),true,(144837/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(13507/100000)⟩,
    ⟨areaIndex (4,6,9),true,(6447/62500)⟩,
    ⟨areaIndex (2,6,7),true,(94469/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(78107/500000)⟩,
    ⟨areaIndex (3,5,6),true,(78107/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[272,
    210,
    266,
    51,
    20,
    10,
    223],⟨areaIndex (3,7,9),true,(1552/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[264,
    235,
    22,
    4,
    35,
    15,
    30],⟨areaIndex (3,6,8),true,(81251/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[265,
    236,
    23,
    5,
    35,
    18,
    221],⟨areaIndex (4,6,7),true,(68883/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[266,
    237,
    24,
    6,
    35,
    15,
    29],⟨areaIndex (6,7,8),true,(186731/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[267,
    238,
    25,
    7,
    35,
    49,
    51],⟨areaIndex (6,7,9),true,(143857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[265,
    16,
    251,
    8,
    301,
    49,
    44],⟨areaIndex (0,4,6),true,(43319/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[266,
    17,
    252,
    9,
    301,
    49,
    44],⟨areaIndex (0,5,6),true,(188183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[261,
    5,
    253,
    264,
    53,
    47,
    273],⟨areaIndex (0,6,9),true,(65191/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,6,9),true,(65191/500000)⟩,
    ⟨areaIndex (0,5,6),true,(188183/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(43319/250000)⟩,
    ⟨areaIndex (6,7,9),true,(143857/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(186731/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(68883/500000)⟩,
    ⟨areaIndex (3,6,8),true,(81251/500000)⟩,
    ⟨areaIndex (3,7,9),true,(1552/15625)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[258,
    5,
    10,
    32,
    42,
    236,
    231],⟨areaIndex (3,6,8),true,(81261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[236,
    223,
    230,
    235,
    50,
    288,
    47],⟨areaIndex (0,5,9),true,(44423/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[237,
    224,
    231,
    236,
    16,
    247,
    40],⟨areaIndex (2,5,9),true,(77103/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[238,
    225,
    232,
    237,
    252,
    247,
    22],⟨areaIndex (2,6,9),true,(4051/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[239,
    226,
    233,
    238,
    19,
    232,
    39],⟨areaIndex (5,6,9),true,(77103/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[240,
    227,
    234,
    239,
    23,
    232,
    39],⟨areaIndex (5,7,9),true,(143543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[227,
    223,
    224,
    1,
    309,
    308,
    37],⟨areaIndex (0,1,9),true,(50089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[228,
    224,
    225,
    2,
    30,
    20,
    27],⟨areaIndex (2,7,9),true,(49147/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,7,9),true,(49147/500000)⟩,
    ⟨areaIndex (0,1,9),true,(50089/500000)⟩,
    ⟨areaIndex (5,7,9),true,(143543/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(77103/500000)⟩,
    ⟨areaIndex (2,6,9),true,(4051/40000)⟩,
    ⟨areaIndex (2,5,9),true,(77103/500000)⟩,
    ⟨areaIndex (0,5,9),true,(44423/200000)⟩,
    ⟨areaIndex (3,6,8),true,(81261/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 22,[10,
    305,
    252],⟨areaIndex (0,2,4),true,(89819/250000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    306,
    251],⟨areaIndex (0,2,5),true,(374183/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    301,
    26],⟨areaIndex (0,3,4),true,(42229/100000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    302,
    26],⟨areaIndex (0,3,5),true,(437397/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[303,
    12,
    21],⟨areaIndex (0,3,9),true,(7191/20000)⟩⟩,
    .regular ⟨.polynomial 27,[287,
    38,
    235],⟨areaIndex (0,4,8),true,(335549/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[288,
    12,
    232],⟨areaIndex (0,5,8),true,(81623/200000)⟩⟩,
    .regular ⟨.polynomial 29,[293,
    45,
    19],⟨areaIndex (0,7,8),true,(80181/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,8),true,(80181/200000)⟩,
    ⟨areaIndex (0,5,8),true,(81623/200000)⟩,
    ⟨areaIndex (0,4,8),true,(335549/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(7191/20000)⟩,
    ⟨areaIndex (0,3,5),true,(437397/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(42229/100000)⟩,
    ⟨areaIndex (0,2,5),true,(374183/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(89819/250000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 30,[45,
    27,
    258],⟨areaIndex (1,2,5),true,(48047/125000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    13],⟨areaIndex (1,2,9),true,(336749/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[283,
    272,
    17],⟨areaIndex (1,3,8),true,(174261/500000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(419963/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[30,
    274,
    24],⟨areaIndex (1,7,8),true,(53071/125000)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(194549/500000)⟩⟩,
    .regular ⟨.polynomial 39,[259,
    19,
    240],⟨areaIndex (2,5,8),true,(170103/500000)⟩⟩,
    .regular ⟨.polynomial 46,[252,
    50,
    241],⟨areaIndex (3,5,8),true,(285711/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,8),true,(285711/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(170103/500000)⟩,
    ⟨areaIndex (1,7,9),true,(194549/500000)⟩,
    ⟨areaIndex (1,7,8),true,(53071/125000)⟩,
    ⟨areaIndex (1,4,7),true,(419963/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(174261/500000)⟩,
    ⟨areaIndex (1,2,9),true,(336749/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(48047/125000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 40,[246,
    36,
    241],⟨areaIndex (4,6,8),true,(4518/15625)⟩⟩,
    .regular ⟨.polynomial 41,[243,
    20,
    242],⟨areaIndex (5,6,8),true,(170103/500000)⟩⟩,
    .regular ⟨.polynomial 42,[244,
    20,
    242],⟨areaIndex (5,7,8),true,(329543/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[329,
    2,
    29,
    281,
    304],⟨areaIndex (1,4,6),true,(137473/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[331,
    58,
    330,
    13,
    309],⟨areaIndex (0,1,8),true,(6121/50000)⟩⟩,
    .regular ⟨.polynomial 7,[331,
    3,
    30,
    283,
    284],⟨areaIndex (0,6,8),true,(7611/62500)⟩⟩,
    .regular ⟨.polynomial 7,[332,
    4,
    31,
    284,
    307],⟨areaIndex (1,5,6),true,(157083/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[327,
    262,
    15,
    279,
    270],⟨areaIndex (0,3,7),true,(127791/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,7),true,(127791/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(157083/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(7611/62500)⟩,
    ⟨areaIndex (0,1,8),true,(6121/50000)⟩,
    ⟨areaIndex (1,4,6),true,(137473/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(329543/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(170103/500000)⟩,
    ⟨areaIndex (4,6,8),true,(4518/15625)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 44,[19,
    258,
    30,
    266,
    247],⟨areaIndex (3,5,9),true,(100351/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[22,
    264,
    1,
    269,
    323],⟨areaIndex (3,4,7),true,(53521/500000)⟩⟩,
    .regular ⟨.polynomial 10,[23,
    256,
    20,
    268,
    269],⟨areaIndex (0,4,9),true,(2339/15625)⟩⟩,
    .regular ⟨.polynomial 11,[304,
    1,
    15,
    283,
    299],⟨areaIndex (2,4,7),true,(104657/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    284,
    305,
    50,
    309],⟨areaIndex (2,5,7),true,(53681/500000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    268,
    18,
    285,
    301],⟨areaIndex (2,3,8),true,(18703/200000)⟩⟩,
    .regular ⟨.polynomial 12,[307,
    269,
    17,
    286,
    277],⟨areaIndex (1,3,7),true,(133913/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[308,
    270,
    18,
    287,
    303],⟨areaIndex (2,7,8),true,(102783/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,7,8),true,(102783/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(133913/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(18703/200000)⟩,
    ⟨areaIndex (2,5,7),true,(53681/500000)⟩,
    ⟨areaIndex (2,4,7),true,(104657/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(2339/15625)⟩,
    ⟨areaIndex (3,4,7),true,(53521/500000)⟩,
    ⟨areaIndex (3,5,9),true,(100351/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 45,[51,
    14,
    294,
    282,
    295],⟨areaIndex (2,6,8),true,(33827/250000)⟩⟩,
    .regular ⟨.polynomial 16,[289,
    14,
    4,
    272,
    280],⟨areaIndex (3,5,7),true,(113043/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    303] ⟨areaIndex (1,2,3),true,(122631/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    278] ⟨areaIndex (3,4,6),true,(39019/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    277] ⟨areaIndex (3,5,6),true,(78237/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    278] ⟨areaIndex (2,3,5),true,(78237/500000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[338,
    1,
    47,
    337,
    342,
    294,
    9],⟨areaIndex (2,6,7),true,(18907/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[339,
    2,
    48,
    338,
    12,
    281,
    273],⟨areaIndex (4,6,9),true,(20639/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,6,9),true,(20639/200000)⟩,
    ⟨areaIndex (2,6,7),true,(18907/200000)⟩,
    ⟨areaIndex (2,3,5),true,(78237/500000)⟩,
    ⟨areaIndex (3,5,6),true,(78237/500000)⟩,
    ⟨areaIndex (3,4,6),true,(39019/250000)⟩,
    ⟨areaIndex (1,2,3),true,(122631/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113043/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(33827/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[336,
    57,
    48,
    339,
    353,
    5,
    30],⟨areaIndex (1,2,6),true,(135243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[337,
    58,
    49,
    340,
    350,
    10,
    27],⟨areaIndex (1,6,7),true,(18167/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[335,
    55,
    328,
    52,
    37,
    284,
    57],⟨areaIndex (3,6,9),true,(136463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[331,
    269,
    325,
    49,
    353,
    20,
    305],⟨areaIndex (1,6,9),true,(20099/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[332,
    270,
    326,
    50,
    20,
    10,
    283],⟨areaIndex (3,7,9),true,(99413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[324,
    295,
    22,
    4,
    34,
    15,
    29],⟨areaIndex (3,6,8),true,(40741/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[325,
    296,
    23,
    5,
    34,
    18,
    281],⟨areaIndex (4,6,7),true,(138041/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[326,
    297,
    24,
    6,
    34,
    15,
    28],⟨areaIndex (6,7,8),true,(2343/12500)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (6,7,8),true,(2343/12500)⟩,
    ⟨areaIndex (4,6,7),true,(138041/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(40741/250000)⟩,
    ⟨areaIndex (3,7,9),true,(99413/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(20099/200000)⟩,
    ⟨areaIndex (3,6,9),true,(136463/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(18167/125000)⟩,
    ⟨areaIndex (1,2,6),true,(135243/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[327,
    298,
    25,
    7,
    34,
    48,
    50],⟨areaIndex (6,7,9),true,(36157/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[325,
    16,
    311,
    8,
    361,
    48,
    43],⟨areaIndex (0,4,6),true,(173427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[326,
    17,
    312,
    9,
    361,
    48,
    43],⟨areaIndex (0,5,6),true,(47269/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[321,
    5,
    313,
    324,
    52,
    46,
    333],⟨areaIndex (0,6,9),true,(653/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[295,
    282,
    289,
    294,
    48,
    347,
    45],⟨areaIndex (0,5,9),true,(223273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[296,
    283,
    290,
    295,
    15,
    306,
    38],⟨areaIndex (2,5,9),true,(2412/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[297,
    284,
    291,
    296,
    311,
    306,
    21],⟨areaIndex (2,6,9),true,(101357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[298,
    285,
    292,
    297,
    18,
    291,
    37],⟨areaIndex (5,6,9),true,(2412/15625)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (5,6,9),true,(2412/15625)⟩,
    ⟨areaIndex (2,6,9),true,(101357/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(2412/15625)⟩,
    ⟨areaIndex (0,5,9),true,(223273/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(653/5000)⟩,
    ⟨areaIndex (0,5,6),true,(47269/250000)⟩,
    ⟨areaIndex (0,4,6),true,(173427/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(36157/250000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[299,
    286,
    293,
    298,
    22,
    291,
    37],⟨areaIndex (5,7,9),true,(143683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[286,
    282,
    283,
    1,
    368,
    367,
    36],⟨areaIndex (0,1,9),true,(100367/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[287,
    283,
    284,
    2,
    29,
    19,
    26],⟨areaIndex (2,7,9),true,(19707/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[288,
    284,
    285,
    3,
    22,
    300],⟨areaIndex (3,5,9),false,(181087/500000)⟩⟩,
    .regular ⟨.polynomial 22,[10,
    365,
    312],⟨areaIndex (0,2,4),true,(359427/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    366,
    311],⟨areaIndex (0,2,5),true,(93769/250000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    361,
    26],⟨areaIndex (0,3,4),true,(422503/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    362,
    26],⟨areaIndex (0,3,5),true,(8771/20000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,5),true,(8771/20000)⟩,
    ⟨areaIndex (0,3,4),true,(422503/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(93769/250000)⟩,
    ⟨areaIndex (0,2,4),true,(359427/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(181087/500000)⟩,
    ⟨areaIndex (2,7,9),true,(19707/200000)⟩,
    ⟨areaIndex (0,1,9),true,(100367/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(143683/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 26,[363,
    12,
    21],⟨areaIndex (0,3,9),true,(360063/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[347,
    38,
    295],⟨areaIndex (0,4,8),true,(20981/62500)⟩⟩,
    .regular ⟨.polynomial 28,[348,
    13,
    292],⟨areaIndex (0,5,8),true,(409273/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[353,
    45,
    19],⟨areaIndex (0,7,8),true,(50277/125000)⟩⟩,
    .regular ⟨.polynomial 30,[45,
    27,
    318],⟨areaIndex (1,2,5),true,(192663/500000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    14],⟨areaIndex (1,2,9),true,(67419/200000)⟩⟩,
    .regular ⟨.polynomial 33,[343,
    332,
    24],⟨areaIndex (1,3,8),true,(87241/250000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(8417/20000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,4,7),true,(8417/20000)⟩,
    ⟨areaIndex (1,3,8),true,(87241/250000)⟩,
    ⟨areaIndex (1,2,9),true,(67419/200000)⟩,
    ⟨areaIndex (1,2,5),true,(192663/500000)⟩,
    ⟨areaIndex (0,7,8),true,(50277/125000)⟩,
    ⟨areaIndex (0,5,8),true,(409273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(20981/62500)⟩,
    ⟨areaIndex (0,3,9),true,(360063/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 37,[30,
    334,
    24],⟨areaIndex (1,7,8),true,(26611/62500)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(390459/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[319,
    20,
    300],⟨areaIndex (2,5,8),true,(21273/62500)⟩⟩,
    .regular ⟨.polynomial 46,[312,
    50,
    301],⟨areaIndex (3,5,8),true,(286351/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[306,
    36,
    301],⟨areaIndex (4,6,8),true,(57839/200000)⟩⟩,
    .regular ⟨.polynomial 41,[303,
    21,
    302],⟨areaIndex (5,6,8),true,(21273/62500)⟩⟩,
    .regular ⟨.polynomial 42,[304,
    21,
    302],⟨areaIndex (5,7,8),true,(329683/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[389,
    2,
    29,
    341,
    364],⟨areaIndex (1,4,6),true,(137531/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,4,6),true,(137531/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(329683/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(21273/62500)⟩,
    ⟨areaIndex (4,6,8),true,(57839/200000)⟩,
    ⟨areaIndex (3,5,8),true,(286351/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(21273/62500)⟩,
    ⟨areaIndex (1,7,9),true,(390459/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(26611/62500)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 6,[391,
    58,
    390,
    13,
    369],⟨areaIndex (0,1,8),true,(122827/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[391,
    3,
    30,
    343,
    344],⟨areaIndex (0,6,8),true,(122019/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[392,
    4,
    31,
    344,
    367],⟨areaIndex (1,5,6),true,(39349/250000)⟩⟩,
    .regular ⟨.polynomial 8,[387,
    322,
    15,
    339,
    330],⟨areaIndex (0,3,7),true,(12813/100000)⟩⟩,
    .regular ⟨.polynomial 44,[19,
    318,
    31,
    326,
    24],⟨areaIndex (0,4,9),true,(14979/100000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    319,
    32,
    327,
    308],⟨areaIndex (3,5,9),true,(100639/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    325,
    2,
    330,
    384],⟨areaIndex (3,4,7),true,(21441/200000)⟩⟩,
    .regular ⟨.polynomial 11,[364,
    0,
    15,
    343,
    359],⟨areaIndex (2,4,7),true,(20973/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,4,7),true,(20973/200000)⟩,
    ⟨areaIndex (3,4,7),true,(21441/200000)⟩,
    ⟨areaIndex (3,5,9),true,(100639/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(14979/100000)⟩,
    ⟨areaIndex (0,3,7),true,(12813/100000)⟩,
    ⟨areaIndex (1,5,6),true,(39349/250000)⟩,
    ⟨areaIndex (0,6,8),true,(122019/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(122827/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 43,[19,
    344,
    365,
    50,
    369],⟨areaIndex (2,5,7),true,(107603/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    328,
    18,
    345,
    361],⟨areaIndex (2,3,8),true,(93653/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[367,
    329,
    17,
    346,
    337],⟨areaIndex (1,3,7),true,(67113/500000)⟩⟩,
    .regular ⟨.polynomial 12,[368,
    330,
    18,
    347,
    363],⟨areaIndex (2,7,8),true,(103023/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[51,
    14,
    354,
    342,
    355],⟨areaIndex (2,6,8),true,(33877/250000)⟩⟩,
    .regular ⟨.polynomial 16,[349,
    14,
    4,
    332,
    340],⟨areaIndex (3,5,7),true,(113141/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    363] ⟨areaIndex (1,2,3),true,(122757/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    338] ⟨areaIndex (3,4,6),true,(156099/1000000)⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,6),true,(156099/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(122757/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113141/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(33877/250000)⟩,
    ⟨areaIndex (2,7,8),true,(103023/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(67113/500000)⟩,
    ⟨areaIndex (2,3,8),true,(93653/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(107603/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    337] ⟨areaIndex (3,5,6),true,(39137/250000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    338] ⟨areaIndex (2,3,5),true,(39137/250000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[398,
    1,
    47,
    397,
    402,
    354,
    9],⟨areaIndex (2,6,7),true,(591/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[399,
    2,
    48,
    398,
    14,
    341,
    333],⟨areaIndex (4,6,9),true,(103217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[396,
    57,
    48,
    399,
    413,
    5,
    30],⟨areaIndex (1,2,6),true,(135331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[397,
    58,
    49,
    400,
    410,
    10,
    27],⟨areaIndex (1,6,7),true,(145617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[395,
    55,
    388,
    52,
    37,
    344,
    57],⟨areaIndex (3,6,9),true,(68323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[391,
    329,
    385,
    50,
    413,
    20,
    365],⟨areaIndex (1,6,9),true,(25133/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,6,9),true,(25133/250000)⟩,
    ⟨areaIndex (3,6,9),true,(68323/500000)⟩,
    ⟨areaIndex (1,6,7),true,(145617/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(135331/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(103217/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(591/6250)⟩,
    ⟨areaIndex (2,3,5),true,(39137/250000)⟩,
    ⟨areaIndex (3,5,6),true,(39137/250000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[392,
    330,
    386,
    51,
    20,
    10,
    343],⟨areaIndex (3,7,9),true,(12433/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[384,
    355,
    22,
    4,
    34,
    15,
    29],⟨areaIndex (3,6,8),true,(8163/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[385,
    356,
    23,
    5,
    34,
    18,
    341],⟨areaIndex (4,6,7),true,(138207/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[386,
    357,
    24,
    6,
    34,
    15,
    28],⟨areaIndex (6,7,8),true,(93907/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[387,
    358,
    25,
    7,
    34,
    49,
    51],⟨areaIndex (6,7,9),true,(145001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[385,
    16,
    371,
    8,
    421,
    48,
    43],⟨areaIndex (0,4,6),true,(34701/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[386,
    17,
    372,
    9,
    421,
    48,
    43],⟨areaIndex (0,5,6),true,(3789/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[381,
    5,
    373,
    384,
    53,
    46,
    393],⟨areaIndex (0,6,9),true,(130717/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,6,9),true,(130717/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(3789/20000)⟩,
    ⟨areaIndex (0,4,6),true,(34701/200000)⟩,
    ⟨areaIndex (6,7,9),true,(145001/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(93907/500000)⟩,
    ⟨areaIndex (4,6,7),true,(138207/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(8163/50000)⟩,
    ⟨areaIndex (3,7,9),true,(12433/125000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[355,
    342,
    349,
    354,
    48,
    407,
    45],⟨areaIndex (0,5,9),true,(22373/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[356,
    343,
    350,
    355,
    15,
    366,
    38],⟨areaIndex (2,5,9),true,(30883/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[357,
    344,
    351,
    356,
    371,
    366,
    21],⟨areaIndex (2,6,9),true,(25349/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[358,
    345,
    352,
    357,
    18,
    351,
    37],⟨areaIndex (5,6,9),true,(30883/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[359,
    346,
    353,
    358,
    22,
    351,
    37],⟨areaIndex (5,7,9),true,(14373/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[346,
    342,
    343,
    1,
    428,
    427,
    36],⟨areaIndex (0,1,9),true,(100471/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[347,
    343,
    344,
    2,
    29,
    19,
    26],⟨areaIndex (2,7,9),true,(98647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[348,
    344,
    345,
    3,
    22,
    360],⟨areaIndex (3,5,9),false,(362163/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,9),false,(362163/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(98647/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(100471/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(14373/100000)⟩,
    ⟨areaIndex (5,6,9),true,(30883/200000)⟩,
    ⟨areaIndex (2,6,9),true,(25349/250000)⟩,
    ⟨areaIndex (2,5,9),true,(30883/200000)⟩,
    ⟨areaIndex (0,5,9),true,(22373/100000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 22,[10,
    425,
    372],⟨areaIndex (0,2,4),true,(71901/200000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    426,
    371],⟨areaIndex (0,2,5),true,(7509/20000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    421,
    26],⟨areaIndex (0,3,4),true,(105651/250000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    422,
    26],⟨areaIndex (0,3,5),true,(219499/500000)⟩⟩,
    .regular ⟨.polynomial 26,[423,
    12,
    21],⟨areaIndex (0,3,9),true,(360363/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[407,
    40,
    355],⟨areaIndex (0,4,8),true,(33579/100000)⟩⟩,
    .regular ⟨.polynomial 28,[408,
    13,
    352],⟨areaIndex (0,5,8),true,(40973/100000)⟩⟩,
    .regular ⟨.polynomial 29,[413,
    45,
    19],⟨areaIndex (0,7,8),true,(402833/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,7,8),true,(402833/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(40973/100000)⟩,
    ⟨areaIndex (0,4,8),true,(33579/100000)⟩,
    ⟨areaIndex (0,3,9),true,(360363/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(219499/500000)⟩,
    ⟨areaIndex (0,3,4),true,(105651/250000)⟩,
    ⟨areaIndex (0,2,5),true,(7509/20000)⟩,
    ⟨areaIndex (0,2,4),true,(71901/200000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 30,[45,
    27,
    378],⟨areaIndex (1,2,5),true,(385727/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    14],⟨areaIndex (1,2,9),true,(337259/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[403,
    392,
    24],⟨areaIndex (1,3,8),true,(17463/50000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(84271/200000)⟩⟩,
    .regular ⟨.polynomial 37,[30,
    394,
    24],⟨areaIndex (1,7,8),true,(426431/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(7823/20000)⟩⟩,
    .regular ⟨.polynomial 39,[379,
    20,
    360],⟨areaIndex (2,5,8),true,(68083/200000)⟩⟩,
    .regular ⟨.polynomial 46,[372,
    49,
    361],⟨areaIndex (3,5,8),true,(286639/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,8),true,(286639/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(68083/200000)⟩,
    ⟨areaIndex (1,7,9),true,(7823/20000)⟩,
    ⟨areaIndex (1,7,8),true,(426431/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(84271/200000)⟩,
    ⟨areaIndex (1,3,8),true,(17463/50000)⟩,
    ⟨areaIndex (1,2,9),true,(337259/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(385727/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 40,[366,
    36,
    361],⟨areaIndex (4,6,8),true,(289217/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[363,
    21,
    362],⟨areaIndex (5,6,8),true,(68083/200000)⟩⟩,
    .regular ⟨.polynomial 42,[364,
    21,
    362],⟨areaIndex (5,7,8),true,(32973/100000)⟩⟩,
    .regular ⟨.polynomial 5,[449,
    2,
    29,
    401,
    424],⟨areaIndex (1,4,6),true,(137561/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[451,
    58,
    450,
    13,
    429],⟨areaIndex (0,1,8),true,(122989/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[451,
    3,
    30,
    403,
    404],⟨areaIndex (0,6,8),true,(30529/250000)⟩⟩,
    .regular ⟨.polynomial 7,[452,
    4,
    31,
    404,
    427],⟨areaIndex (1,5,6),true,(78761/500000)⟩⟩,
    .regular ⟨.polynomial 8,[447,
    382,
    15,
    399,
    390],⟨areaIndex (0,3,7),true,(12829/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,7),true,(12829/100000)⟩,
    ⟨areaIndex (1,5,6),true,(78761/500000)⟩,
    ⟨areaIndex (0,6,8),true,(30529/250000)⟩,
    ⟨areaIndex (0,1,8),true,(122989/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(137561/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(32973/100000)⟩,
    ⟨areaIndex (5,6,8),true,(68083/200000)⟩,
    ⟨areaIndex (4,6,8),true,(289217/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 44,[19,
    378,
    31,
    386,
    24],⟨areaIndex (0,4,9),true,(149989/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    379,
    32,
    387,
    368],⟨areaIndex (3,5,9),true,(10077/100000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    385,
    2,
    390,
    444],⟨areaIndex (3,4,7),true,(107283/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[424,
    0,
    15,
    403,
    419],⟨areaIndex (2,4,7),true,(104981/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    404,
    425,
    50,
    429],⟨areaIndex (2,5,7),true,(107697/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    388,
    18,
    405,
    421],⟨areaIndex (2,3,8),true,(93737/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[427,
    389,
    17,
    406,
    397],⟨areaIndex (1,3,7),true,(26879/200000)⟩⟩,
    .regular ⟨.polynomial 12,[428,
    390,
    18,
    407,
    423],⟨areaIndex (2,7,8),true,(103153/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,7,8),true,(103153/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(26879/200000)⟩,
    ⟨areaIndex (2,3,8),true,(93737/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(107697/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(104981/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(107283/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(10077/100000)⟩,
    ⟨areaIndex (0,4,9),true,(149989/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 45,[51,
    14,
    414,
    402,
    415],⟨areaIndex (2,6,8),true,(67799/500000)⟩⟩,
    .regular ⟨.polynomial 16,[409,
    14,
    4,
    392,
    400],⟨areaIndex (3,5,7),true,(56589/500000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    423] ⟨areaIndex (1,2,3),true,(122817/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    398] ⟨areaIndex (3,4,6),true,(156111/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    397] ⟨areaIndex (3,5,6),true,(15657/100000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    398] ⟨areaIndex (2,3,5),true,(15657/100000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[458,
    1,
    47,
    457,
    462,
    414,
    9],⟨areaIndex (2,6,7),true,(9457/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[459,
    2,
    48,
    458,
    14,
    401,
    393],⟨areaIndex (4,6,9),true,(51627/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,6,9),true,(51627/500000)⟩,
    ⟨areaIndex (2,6,7),true,(9457/100000)⟩,
    ⟨areaIndex (2,3,5),true,(15657/100000)⟩,
    ⟨areaIndex (3,5,6),true,(15657/100000)⟩,
    ⟨areaIndex (3,4,6),true,(156111/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(122817/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(56589/500000)⟩,
    ⟨areaIndex (2,6,8),true,(67799/500000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[456,
    57,
    48,
    459,
    473,
    5,
    30],⟨areaIndex (1,2,6),true,(135373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[457,
    58,
    49,
    460,
    470,
    10,
    27],⟨areaIndex (1,6,7),true,(72881/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[455,
    55,
    448,
    52,
    37,
    404,
    57],⟨areaIndex (3,6,9),true,(34189/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[451,
    389,
    445,
    50,
    473,
    20,
    425],⟨areaIndex (1,6,9),true,(50273/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[452,
    390,
    446,
    51,
    20,
    10,
    403],⟨areaIndex (3,7,9),true,(99487/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[444,
    415,
    22,
    4,
    34,
    15,
    29],⟨areaIndex (3,6,8),true,(163421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[445,
    416,
    23,
    5,
    34,
    18,
    401],⟨areaIndex (4,6,7),true,(1383/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[446,
    417,
    24,
    6,
    34,
    15,
    28],⟨areaIndex (6,7,8),true,(18801/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (6,7,8),true,(18801/100000)⟩,
    ⟨areaIndex (4,6,7),true,(1383/10000)⟩,
    ⟨areaIndex (3,6,8),true,(163421/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(99487/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(50273/500000)⟩,
    ⟨areaIndex (3,6,9),true,(34189/250000)⟩,
    ⟨areaIndex (1,6,7),true,(72881/500000)⟩,
    ⟨areaIndex (1,2,6),true,(135373/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[447,
    418,
    25,
    7,
    34,
    49,
    51],⟨areaIndex (6,7,9),true,(145179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[445,
    16,
    431,
    8,
    481,
    48,
    43],⟨areaIndex (0,4,6),true,(173547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[446,
    17,
    432,
    9,
    481,
    48,
    43],⟨areaIndex (0,5,6),true,(189603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[441,
    5,
    433,
    444,
    53,
    46,
    453],⟨areaIndex (0,6,9),true,(130783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[415,
    402,
    409,
    414,
    48,
    467,
    45],⟨areaIndex (0,5,9),true,(55977/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[416,
    403,
    410,
    415,
    15,
    426,
    38],⟨areaIndex (2,5,9),true,(154429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[417,
    404,
    411,
    416,
    431,
    426,
    21],⟨areaIndex (2,6,9),true,(50707/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[418,
    405,
    412,
    417,
    18,
    411,
    37],⟨areaIndex (5,6,9),true,(154429/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (5,6,9),true,(154429/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(50707/500000)⟩,
    ⟨areaIndex (2,5,9),true,(154429/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(55977/250000)⟩,
    ⟨areaIndex (0,6,9),true,(130783/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(189603/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(173547/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145179/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[419,
    406,
    413,
    418,
    22,
    411,
    37],⟨areaIndex (5,7,9),true,(143747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[406,
    402,
    403,
    1,
    488,
    487,
    36],⟨areaIndex (0,1,9),true,(3141/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[407,
    403,
    404,
    2,
    29,
    19,
    26],⟨areaIndex (2,7,9),true,(987/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[408,
    404,
    405,
    3,
    22,
    420],⟨areaIndex (3,5,9),false,(4527/12500)⟩⟩,
    .regular ⟨.polynomial 22,[10,
    485,
    432],⟨areaIndex (0,2,4),true,(359547/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    486,
    431],⟨areaIndex (0,2,5),true,(375603/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    481,
    26],⟨areaIndex (0,3,4),true,(211329/500000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    482,
    26],⟨areaIndex (0,3,5),true,(439173/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,5),true,(439173/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(211329/500000)⟩,
    ⟨areaIndex (0,2,5),true,(375603/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(359547/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(4527/12500)⟩,
    ⟨areaIndex (2,7,9),true,(987/10000)⟩,
    ⟨areaIndex (0,1,9),true,(3141/31250)⟩,
    ⟨areaIndex (5,7,9),true,(143747/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 26,[483,
    12,
    21],⟨areaIndex (0,3,9),true,(360539/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[467,
    40,
    415],⟨areaIndex (0,4,8),true,(335989/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[468,
    13,
    412],⟨areaIndex (0,5,8),true,(102477/250000)⟩⟩,
    .regular ⟨.polynomial 29,[473,
    45,
    19],⟨areaIndex (0,7,8),true,(201563/500000)⟩⟩,
    .regular ⟨.polynomial 30,[45,
    27,
    438],⟨areaIndex (1,2,5),true,(77179/200000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    14],⟨areaIndex (1,2,9),true,(337333/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[463,
    452,
    24],⟨areaIndex (1,3,8),true,(349421/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(421623/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,4,7),true,(421623/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(349421/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(337333/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(77179/200000)⟩,
    ⟨areaIndex (0,7,8),true,(201563/500000)⟩,
    ⟨areaIndex (0,5,8),true,(102477/250000)⟩,
    ⟨areaIndex (0,4,8),true,(335989/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(360539/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 37,[30,
    454,
    24],⟨areaIndex (1,7,8),true,(106693/250000)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(391487/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[439,
    20,
    420],⟨areaIndex (2,5,8),true,(340429/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[432,
    49,
    421],⟨areaIndex (3,5,8),true,(28677/100000)⟩⟩,
    .regular ⟨.polynomial 40,[426,
    36,
    421],⟨areaIndex (4,6,8),true,(144627/500000)⟩⟩,
    .regular ⟨.polynomial 41,[423,
    21,
    422],⟨areaIndex (5,6,8),true,(340429/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[424,
    21,
    422],⟨areaIndex (5,7,8),true,(329747/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[509,
    2,
    29,
    461,
    484],⟨areaIndex (1,4,6),true,(8599/62500)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (1,4,6),true,(8599/62500)⟩,
    ⟨areaIndex (5,7,8),true,(329747/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(340429/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(144627/500000)⟩,
    ⟨areaIndex (3,5,8),true,(28677/100000)⟩,
    ⟨areaIndex (2,5,8),true,(340429/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(391487/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(106693/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 6,[511,
    58,
    510,
    13,
    489],⟨areaIndex (0,1,8),true,(30763/250000)⟩⟩,
    .regular ⟨.polynomial 7,[511,
    3,
    30,
    463,
    464],⟨areaIndex (0,6,8),true,(24431/200000)⟩⟩,
    .regular ⟨.polynomial 7,[512,
    4,
    31,
    464,
    487],⟨areaIndex (1,5,6),true,(157571/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[507,
    442,
    15,
    459,
    450],⟨areaIndex (0,3,7),true,(25673/200000)⟩⟩,
    .regular ⟨.polynomial 44,[19,
    438,
    31,
    446,
    24],⟨areaIndex (0,4,9),true,(150081/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    439,
    32,
    447,
    428],⟨areaIndex (3,5,9),true,(100831/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    445,
    2,
    450,
    504],⟨areaIndex (3,4,7),true,(2683/25000)⟩⟩,
    .regular ⟨.polynomial 11,[484,
    0,
    15,
    463,
    479],⟨areaIndex (2,4,7),true,(52521/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,4,7),true,(52521/500000)⟩,
    ⟨areaIndex (3,4,7),true,(2683/25000)⟩,
    ⟨areaIndex (3,5,9),true,(100831/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(150081/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(25673/200000)⟩,
    ⟨areaIndex (1,5,6),true,(157571/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(24431/200000)⟩,
    ⟨areaIndex (0,1,8),true,(30763/250000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 43,[19,
    464,
    485,
    50,
    489],⟨areaIndex (2,5,7),true,(21547/200000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    448,
    18,
    465,
    481],⟨areaIndex (2,3,8),true,(93781/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[487,
    449,
    17,
    466,
    457],⟨areaIndex (1,3,7),true,(134483/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[488,
    450,
    18,
    467,
    483],⟨areaIndex (2,7,8),true,(5161/50000)⟩⟩,
    .regular ⟨.polynomial 45,[51,
    14,
    474,
    462,
    475],⟨areaIndex (2,6,8),true,(67819/500000)⟩⟩,
    .regular ⟨.polynomial 16,[469,
    14,
    4,
    452,
    460],⟨areaIndex (3,5,7),true,(14149/125000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    483] ⟨areaIndex (1,2,3),true,(30711/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    458] ⟨areaIndex (3,4,6),true,(156131/1000000)⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,6),true,(156131/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(30711/250000)⟩,
    ⟨areaIndex (3,5,7),true,(14149/125000)⟩,
    ⟨areaIndex (2,6,8),true,(67819/500000)⟩,
    ⟨areaIndex (2,7,8),true,(5161/50000)⟩,
    ⟨areaIndex (1,3,7),true,(134483/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(93781/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(21547/200000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    457] ⟨areaIndex (3,5,6),true,(4893/31250)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    458] ⟨areaIndex (2,3,5),true,(4893/31250)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[518,
    1,
    47,
    517,
    522,
    474,
    9],⟨areaIndex (2,6,7),true,(47287/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[519,
    2,
    48,
    518,
    14,
    461,
    453],⟨areaIndex (4,6,9),true,(103271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[516,
    57,
    48,
    519,
    533,
    5,
    30],⟨areaIndex (1,2,6),true,(135393/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[517,
    58,
    49,
    520,
    530,
    10,
    27],⟨areaIndex (1,6,7),true,(29167/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[515,
    55,
    508,
    52,
    37,
    464,
    57],⟨areaIndex (3,6,9),true,(136817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[511,
    449,
    505,
    50,
    533,
    20,
    485],⟨areaIndex (1,6,9),true,(12569/125000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,6,9),true,(12569/125000)⟩,
    ⟨areaIndex (3,6,9),true,(136817/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(29167/200000)⟩,
    ⟨areaIndex (1,2,6),true,(135393/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(103271/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(47287/500000)⟩,
    ⟨areaIndex (2,3,5),true,(4893/31250)⟩,
    ⟨areaIndex (3,5,6),true,(4893/31250)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[512,
    450,
    506,
    51,
    20,
    10,
    463],⟨areaIndex (3,7,9),true,(49749/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[504,
    475,
    22,
    4,
    34,
    15,
    29],⟨areaIndex (3,6,8),true,(163503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[505,
    476,
    23,
    5,
    34,
    18,
    461],⟨areaIndex (4,6,7),true,(138349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[506,
    477,
    24,
    6,
    34,
    15,
    28],⟨areaIndex (6,7,8),true,(18811/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[507,
    478,
    25,
    7,
    34,
    49,
    51],⟨areaIndex (6,7,9),true,(145263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[505,
    16,
    491,
    8,
    541,
    48,
    43],⟨areaIndex (0,4,6),true,(173597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[506,
    17,
    492,
    9,
    541,
    48,
    43],⟨areaIndex (0,5,6),true,(94833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[501,
    5,
    493,
    504,
    53,
    46,
    513],⟨areaIndex (0,6,9),true,(65409/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,6,9),true,(65409/500000)⟩,
    ⟨areaIndex (0,5,6),true,(94833/500000)⟩,
    ⟨areaIndex (0,4,6),true,(173597/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145263/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(18811/100000)⟩,
    ⟨areaIndex (4,6,7),true,(138349/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(163503/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(49749/500000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[475,
    462,
    469,
    474,
    48,
    527,
    45],⟨areaIndex (0,5,9),true,(111989/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[476,
    463,
    470,
    475,
    15,
    486,
    38],⟨areaIndex (2,5,9),true,(2413/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[477,
    464,
    471,
    476,
    491,
    486,
    21],⟨areaIndex (2,6,9),true,(50711/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[478,
    465,
    472,
    477,
    18,
    471,
    37],⟨areaIndex (5,6,9),true,(2413/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[479,
    466,
    473,
    478,
    22,
    471,
    37],⟨areaIndex (5,7,9),true,(143753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[466,
    462,
    463,
    1,
    548,
    547,
    36],⟨areaIndex (0,1,9),true,(6283/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[467,
    463,
    464,
    2,
    29,
    19,
    26],⟨areaIndex (2,7,9),true,(3949/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[468,
    464,
    465,
    3,
    22,
    480],⟨areaIndex (3,5,9),false,(362159/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,9),false,(362159/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(3949/40000)⟩,
    ⟨areaIndex (0,1,9),true,(6283/62500)⟩,
    ⟨areaIndex (5,7,9),true,(143753/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(2413/15625)⟩,
    ⟨areaIndex (2,6,9),true,(50711/500000)⟩,
    ⟨areaIndex (2,5,9),true,(2413/15625)⟩,
    ⟨areaIndex (0,5,9),true,(111989/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 22,[10,
    545,
    492],⟨areaIndex (0,2,4),true,(359597/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    546,
    491],⟨areaIndex (0,2,5),true,(187833/500000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    541,
    26],⟨areaIndex (0,3,4),true,(52841/125000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    542,
    26],⟨areaIndex (0,3,5),true,(219621/500000)⟩⟩,
    .regular ⟨.polynomial 26,[543,
    12,
    21],⟨areaIndex (0,3,9),true,(72127/200000)⟩⟩,
    .regular ⟨.polynomial 27,[527,
    40,
    475],⟨areaIndex (0,4,8),true,(336081/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[528,
    13,
    472],⟨areaIndex (0,5,8),true,(204989/500000)⟩⟩,
    .regular ⟨.polynomial 29,[533,
    45,
    19],⟨areaIndex (0,7,8),true,(80653/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,7,8),true,(80653/200000)⟩,
    ⟨areaIndex (0,5,8),true,(204989/500000)⟩,
    ⟨areaIndex (0,4,8),true,(336081/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(72127/200000)⟩,
    ⟨areaIndex (0,3,5),true,(219621/500000)⟩,
    ⟨areaIndex (0,3,4),true,(52841/125000)⟩,
    ⟨areaIndex (0,2,5),true,(187833/500000)⟩,
    ⟨areaIndex (0,2,4),true,(359597/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 30,[45,
    27,
    498],⟨areaIndex (1,2,5),true,(96491/250000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    14],⟨areaIndex (1,2,9),true,(337367/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[523,
    512,
    24],⟨areaIndex (1,3,8),true,(349503/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(52721/125000)⟩⟩,
    .regular ⟨.polynomial 37,[30,
    514,
    24],⟨areaIndex (1,7,8),true,(85389/200000)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(7833/20000)⟩⟩,
    .regular ⟨.polynomial 39,[499,
    20,
    480],⟨areaIndex (2,5,8),true,(21277/62500)⟩⟩,
    .regular ⟨.polynomial 46,[492,
    49,
    481],⟨areaIndex (3,5,8),true,(286831/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (3,5,8),true,(286831/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(21277/62500)⟩,
    ⟨areaIndex (1,7,9),true,(7833/20000)⟩,
    ⟨areaIndex (1,7,8),true,(85389/200000)⟩,
    ⟨areaIndex (1,4,7),true,(52721/125000)⟩,
    ⟨areaIndex (1,3,8),true,(349503/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(337367/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(96491/250000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 40,[486,
    36,
    481],⟨areaIndex (4,6,8),true,(289271/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[483,
    21,
    482],⟨areaIndex (5,6,8),true,(21277/62500)⟩⟩,
    .regular ⟨.polynomial 42,[484,
    21,
    482],⟨areaIndex (5,7,8),true,(329753/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[569,
    2,
    29,
    521,
    544],⟨areaIndex (1,4,6),true,(34401/250000)⟩⟩,
    .regular ⟨.polynomial 6,[571,
    58,
    570,
    13,
    549],⟨areaIndex (0,1,8),true,(61539/500000)⟩⟩,
    .regular ⟨.polynomial 7,[571,
    3,
    30,
    523,
    524],⟨areaIndex (0,6,8),true,(12217/100000)⟩⟩,
    .regular ⟨.polynomial 7,[572,
    4,
    31,
    524,
    547],⟨areaIndex (1,5,6),true,(157591/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[567,
    502,
    15,
    519,
    510],⟨areaIndex (0,3,7),true,(128401/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,7),true,(128401/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(157591/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(12217/100000)⟩,
    ⟨areaIndex (0,1,8),true,(61539/500000)⟩,
    ⟨areaIndex (1,4,6),true,(34401/250000)⟩,
    ⟨areaIndex (5,7,8),true,(329753/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(21277/62500)⟩,
    ⟨areaIndex (4,6,8),true,(289271/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 44,[19,
    498,
    31,
    506,
    24],⟨areaIndex (0,4,9),true,(37531/250000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    499,
    32,
    507,
    488],⟨areaIndex (3,5,9),true,(5043/50000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    505,
    2,
    510,
    564],⟨areaIndex (3,4,7),true,(107343/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[544,
    0,
    15,
    523,
    539],⟨areaIndex (2,4,7),true,(4203/40000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    524,
    545,
    50,
    549],⟨areaIndex (2,5,7),true,(107749/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    508,
    18,
    525,
    541],⟨areaIndex (2,3,8),true,(46901/500000)⟩⟩,
    .regular ⟨.polynomial 12,[547,
    509,
    17,
    526,
    517],⟨areaIndex (1,3,7),true,(2102/15625)⟩⟩,
    .regular ⟨.polynomial 12,[548,
    510,
    18,
    527,
    543],⟨areaIndex (2,7,8),true,(20651/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,7,8),true,(20651/200000)⟩,
    ⟨areaIndex (1,3,7),true,(2102/15625)⟩,
    ⟨areaIndex (2,3,8),true,(46901/500000)⟩,
    ⟨areaIndex (2,5,7),true,(107749/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(4203/40000)⟩,
    ⟨areaIndex (3,4,7),true,(107343/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(5043/50000)⟩,
    ⟨areaIndex (0,4,9),true,(37531/250000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 45,[51,
    14,
    534,
    522,
    535],⟨areaIndex (2,6,8),true,(16957/125000)⟩⟩,
    .regular ⟨.polynomial 16,[529,
    14,
    4,
    512,
    520],⟨areaIndex (3,5,7),true,(113197/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    543] ⟨areaIndex (1,2,3),true,(15357/125000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    518] ⟨areaIndex (3,4,6),true,(7807/50000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    517] ⟨areaIndex (3,5,6),true,(78289/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    518] ⟨areaIndex (2,3,5),true,(78289/500000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[578,
    1,
    47,
    577,
    582,
    534,
    9],⟨areaIndex (2,6,7),true,(5911/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[579,
    2,
    48,
    578,
    14,
    521,
    513],⟨areaIndex (4,6,9),true,(103279/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,9),true,(103279/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(5911/62500)⟩,
    ⟨areaIndex (2,3,5),true,(78289/500000)⟩,
    ⟨areaIndex (3,5,6),true,(78289/500000)⟩,
    ⟨areaIndex (3,4,6),true,(7807/50000)⟩,
    ⟨areaIndex (1,2,3),true,(15357/125000)⟩,
    ⟨areaIndex (3,5,7),true,(113197/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(16957/125000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[576,
    57,
    48,
    579,
    593,
    5,
    30],⟨areaIndex (1,2,6),true,(67701/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[577,
    58,
    49,
    580,
    590,
    10,
    27],⟨areaIndex (1,6,7),true,(145871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[575,
    55,
    568,
    52,
    37,
    524,
    57],⟨areaIndex (3,6,9),true,(2737/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[571,
    509,
    565,
    50,
    593,
    20,
    545],⟨areaIndex (1,6,9),true,(50277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[572,
    510,
    566,
    51,
    20,
    10,
    523],⟨areaIndex (3,7,9),true,(99503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[564,
    535,
    22,
    4,
    34,
    15,
    29],⟨areaIndex (3,6,8),true,(163541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[565,
    536,
    23,
    5,
    34,
    18,
    521],⟨areaIndex (4,6,7),true,(17297/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[566,
    537,
    24,
    6,
    34,
    15,
    28],⟨areaIndex (6,7,8),true,(588/3125)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (6,7,8),true,(588/3125)⟩,
    ⟨areaIndex (4,6,7),true,(17297/125000)⟩,
    ⟨areaIndex (3,6,8),true,(163541/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(99503/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(50277/500000)⟩,
    ⟨areaIndex (3,6,9),true,(2737/20000)⟩,
    ⟨areaIndex (1,6,7),true,(145871/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(67701/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[567,
    538,
    25,
    7,
    34,
    49,
    51],⟨areaIndex (6,7,9),true,(145303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[565,
    16,
    551,
    8,
    601,
    48,
    43],⟨areaIndex (0,4,6),true,(21703/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[566,
    17,
    552,
    9,
    601,
    48,
    43],⟨areaIndex (0,5,6),true,(189691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[561,
    5,
    553,
    564,
    53,
    46,
    573],⟨areaIndex (0,6,9),true,(26167/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[535,
    522,
    529,
    534,
    48,
    587,
    45],⟨areaIndex (0,5,9),true,(112003/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[536,
    523,
    530,
    535,
    15,
    546,
    38],⟨areaIndex (2,5,9),true,(154433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[537,
    524,
    531,
    536,
    551,
    546,
    21],⟨areaIndex (2,6,9),true,(4057/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[538,
    525,
    532,
    537,
    18,
    531,
    37],⟨areaIndex (5,6,9),true,(154433/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (5,6,9),true,(154433/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(4057/40000)⟩,
    ⟨areaIndex (2,5,9),true,(154433/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(112003/500000)⟩,
    ⟨areaIndex (0,6,9),true,(26167/200000)⟩,
    ⟨areaIndex (0,5,6),true,(189691/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21703/125000)⟩,
    ⟨areaIndex (6,7,9),true,(145303/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[539,
    526,
    533,
    538,
    22,
    531,
    37],⟨areaIndex (5,7,9),true,(28751/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[526,
    522,
    523,
    1,
    608,
    607,
    36],⟨areaIndex (0,1,9),true,(20107/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[527,
    523,
    524,
    2,
    29,
    19,
    26],⟨areaIndex (2,7,9),true,(98737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[528,
    524,
    525,
    3,
    22,
    540],⟨areaIndex (3,5,9),false,(181079/500000)⟩⟩,
    .regular ⟨.polynomial 22,[10,
    605,
    552],⟨areaIndex (0,2,4),true,(44953/125000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    606,
    551],⟨areaIndex (0,2,5),true,(375691/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[12,
    601,
    26],⟨areaIndex (0,3,4),true,(105691/250000)⟩⟩,
    .regular ⟨.polynomial 25,[12,
    602,
    26],⟨areaIndex (0,3,5),true,(439269/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,3,5),true,(439269/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(105691/250000)⟩,
    ⟨areaIndex (0,2,5),true,(375691/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(44953/125000)⟩,
    ⟨areaIndex (3,5,9),false,(181079/500000)⟩,
    ⟨areaIndex (2,7,9),true,(98737/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(20107/200000)⟩,
    ⟨areaIndex (5,7,9),true,(28751/200000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 26,[603,
    12,
    21],⟨areaIndex (0,3,9),true,(72137/200000)⟩⟩,
    .regular ⟨.polynomial 27,[587,
    40,
    535],⟨areaIndex (0,4,8),true,(84031/250000)⟩⟩,
    .regular ⟨.polynomial 28,[588,
    13,
    532],⟨areaIndex (0,5,8),true,(205003/500000)⟩⟩,
    .regular ⟨.polynomial 29,[593,
    45,
    19],⟨areaIndex (0,7,8),true,(40333/100000)⟩⟩,
    .regular ⟨.polynomial 30,[45,
    27,
    558],⟨areaIndex (1,2,5),true,(385993/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    25,
    14],⟨areaIndex (1,2,9),true,(337381/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[583,
    572,
    24],⟨areaIndex (1,3,8),true,(349541/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[51,
    29,
    24],⟨areaIndex (1,4,7),true,(421851/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,4,7),true,(421851/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(349541/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(337381/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(385993/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(40333/100000)⟩,
    ⟨areaIndex (0,5,8),true,(205003/500000)⟩,
    ⟨areaIndex (0,4,8),true,(84031/250000)⟩,
    ⟨areaIndex (0,3,9),true,(72137/200000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 37,[30,
    574,
    24],⟨areaIndex (1,7,8),true,(427031/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[31,
    29,
    24],⟨areaIndex (1,7,9),true,(24483/62500)⟩⟩,
    .regular ⟨.polynomial 39,[559,
    20,
    540],⟨areaIndex (2,5,8),true,(340433/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[552,
    49,
    541],⟨areaIndex (3,5,8),true,(14343/50000)⟩⟩,
    .regular ⟨.polynomial 40,[546,
    36,
    541],⟨areaIndex (4,6,8),true,(289279/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[543,
    21,
    542],⟨areaIndex (5,6,8),true,(340433/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[544,
    21,
    542],⟨areaIndex (5,7,8),true,(65951/200000)⟩⟩,
    .regular ⟨.polynomial 5,[629,
    2,
    29,
    581,
    604],⟨areaIndex (1,4,6),true,(27523/200000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,4,6),true,(27523/200000)⟩,
    ⟨areaIndex (5,7,8),true,(65951/200000)⟩,
    ⟨areaIndex (5,6,8),true,(340433/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(289279/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(14343/50000)⟩,
    ⟨areaIndex (2,5,8),true,(340433/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(24483/62500)⟩,
    ⟨areaIndex (1,7,8),true,(427031/1000000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 6,[631,
    58,
    630,
    13,
    609],⟨areaIndex (0,1,8),true,(7693/62500)⟩⟩,
    .regular ⟨.polynomial 7,[631,
    3,
    30,
    583,
    584],⟨areaIndex (0,6,8),true,(1909/15625)⟩⟩,
    .regular ⟨.polynomial 7,[632,
    4,
    31,
    584,
    607],⟨areaIndex (1,5,6),true,(157599/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[627,
    562,
    15,
    579,
    570],⟨areaIndex (0,3,7),true,(64209/500000)⟩⟩,
    .regular ⟨.polynomial 44,[19,
    558,
    31,
    566,
    24],⟨areaIndex (0,4,9),true,(30029/200000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    559,
    32,
    567,
    548],⟨areaIndex (3,5,9),true,(100873/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    565,
    2,
    570,
    624],⟨areaIndex (3,4,7),true,(21471/200000)⟩⟩,
    .regular ⟨.polynomial 11,[604,
    0,
    15,
    583,
    599],⟨areaIndex (2,4,7),true,(52547/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,4,7),true,(52547/500000)⟩,
    ⟨areaIndex (3,4,7),true,(21471/200000)⟩,
    ⟨areaIndex (3,5,9),true,(100873/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(30029/200000)⟩,
    ⟨areaIndex (0,3,7),true,(64209/500000)⟩,
    ⟨areaIndex (1,5,6),true,(157599/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(1909/15625)⟩,
    ⟨areaIndex (0,1,8),true,(7693/62500)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 43,[19,
    584,
    605,
    50,
    609],⟨areaIndex (2,5,7),true,(26939/250000)⟩⟩,
    .regular ⟨.polynomial 47,[54,
    568,
    18,
    585,
    601],⟨areaIndex (2,3,8),true,(23453/250000)⟩⟩,
    .regular ⟨.polynomial 12,[607,
    569,
    17,
    586,
    577],⟨areaIndex (1,3,7),true,(2691/20000)⟩⟩,
    .regular ⟨.polynomial 12,[608,
    570,
    18,
    587,
    603],⟨areaIndex (2,7,8),true,(12909/125000)⟩⟩,
    .regular ⟨.polynomial 45,[51,
    14,
    594,
    582,
    595],⟨areaIndex (2,6,8),true,(8479/62500)⟩⟩,
    .regular ⟨.polynomial 16,[589,
    14,
    4,
    572,
    580],⟨areaIndex (3,5,7),true,(113199/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    603] ⟨areaIndex (1,2,3),true,(122861/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    578] ⟨areaIndex (3,4,6),true,(9759/62500)⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,6),true,(9759/62500)⟩,
    ⟨areaIndex (1,2,3),true,(122861/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113199/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(8479/62500)⟩,
    ⟨areaIndex (2,7,8),true,(12909/125000)⟩,
    ⟨areaIndex (1,3,7),true,(2691/20000)⟩,
    ⟨areaIndex (2,3,8),true,(23453/250000)⟩,
    ⟨areaIndex (2,5,7),true,(26939/250000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.barycentric ⟨(0,3,5),6,2,7,false⟩,[636,
    59,
    45,
    635,
    640,
    592,
    7],⟨areaIndex (2,6,7),true,(94577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[637,
    60,
    46,
    636,
    12,
    579,
    571],⟨areaIndex (4,6,9),true,(103283/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[634,
    55,
    46,
    637,
    651,
    3,
    28],⟨areaIndex (1,2,6),true,(67703/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[635,
    56,
    47,
    638,
    648,
    8,
    25],⟨areaIndex (1,6,7),true,(4559/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[633,
    53,
    626,
    50,
    35,
    582,
    55],⟨areaIndex (3,6,9),true,(34217/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[629,
    567,
    623,
    48,
    651,
    18,
    603],⟨areaIndex (1,6,9),true,(20111/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[630,
    568,
    624,
    49,
    18,
    8,
    581],⟨areaIndex (3,7,9),true,(19901/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[622,
    593,
    20,
    4,
    32,
    13,
    27],⟨areaIndex (3,6,8),true,(4089/25000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,6,8),true,(4089/25000)⟩,
    ⟨areaIndex (3,7,9),true,(19901/200000)⟩,
    ⟨areaIndex (1,6,9),true,(20111/200000)⟩,
    ⟨areaIndex (3,6,9),true,(34217/250000)⟩,
    ⟨areaIndex (1,6,7),true,(4559/31250)⟩,
    ⟨areaIndex (1,2,6),true,(67703/500000)⟩,
    ⟨areaIndex (4,6,9),true,(103283/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(94577/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[623,
    594,
    21,
    5,
    32,
    16,
    579],⟨areaIndex (4,6,7),true,(138391/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[624,
    595,
    22,
    6,
    32,
    13,
    26],⟨areaIndex (6,7,8),true,(23523/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[625,
    596,
    23,
    7,
    32,
    47,
    49],⟨areaIndex (6,7,9),true,(72661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[623,
    14,
    609,
    8,
    659,
    46,
    41],⟨areaIndex (0,4,6),true,(173637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[624,
    15,
    610,
    9,
    659,
    46,
    41],⟨areaIndex (0,5,6),true,(189701/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[619,
    5,
    611,
    622,
    51,
    44,
    631],⟨areaIndex (0,6,9),true,(130843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[593,
    580,
    587,
    592,
    46,
    645,
    43],⟨areaIndex (0,5,9),true,(224017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[594,
    581,
    588,
    593,
    73,
    604,
    36],⟨areaIndex (2,5,9),true,(77217/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,5,9),true,(77217/500000)⟩,
    ⟨areaIndex (0,5,9),true,(224017/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(130843/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(189701/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(173637/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(72661/500000)⟩,
    ⟨areaIndex (6,7,8),true,(23523/125000)⟩,
    ⟨areaIndex (4,6,7),true,(138391/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[595,
    582,
    589,
    594,
    609,
    604,
    19],⟨areaIndex (2,6,9),true,(101427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[596,
    583,
    590,
    595,
    76,
    589,
    35],⟨areaIndex (5,6,9),true,(77217/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[597,
    584,
    591,
    596,
    20,
    589,
    35],⟨areaIndex (5,7,9),true,(35939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[584,
    580,
    581,
    1,
    666,
    665,
    34],⟨areaIndex (0,1,9),true,(100537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[585,
    581,
    582,
    2,
    27,
    19,
    24],⟨areaIndex (2,7,9),true,(98743/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[9,
    662,
    609],⟨areaIndex (0,2,4),true,(359637/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[9,
    663,
    608],⟨areaIndex (0,2,5),true,(375701/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[11,
    658,
    23],⟨areaIndex (0,3,4),true,(422781/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,4),true,(422781/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(375701/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(359637/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(98743/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(100537/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(35939/250000)⟩,
    ⟨areaIndex (5,6,9),true,(77217/500000)⟩,
    ⟨areaIndex (2,6,9),true,(101427/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 25,[11,
    659,
    83],⟨areaIndex (0,3,5),true,(439279/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[660,
    11,
    20],⟨areaIndex (0,3,9),true,(360711/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[644,
    37,
    592],⟨areaIndex (0,4,8),true,(67229/200000)⟩⟩,
    .regular ⟨.polynomial 28,[645,
    12,
    589],⟨areaIndex (0,5,8),true,(410017/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[650,
    42,
    18],⟨areaIndex (0,7,8),true,(2521/6250)⟩⟩,
    .regular ⟨.polynomial 30,[42,
    26,
    615],⟨areaIndex (1,2,5),true,(77201/200000)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    24,
    13],⟨areaIndex (1,2,9),true,(84347/250000)⟩⟩,
    .regular ⟨.polynomial 33,[640,
    629,
    23],⟨areaIndex (1,3,8),true,(8739/25000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (1,3,8),true,(8739/25000)⟩,
    ⟨areaIndex (1,2,9),true,(84347/250000)⟩,
    ⟨areaIndex (1,2,5),true,(77201/200000)⟩,
    ⟨areaIndex (0,7,8),true,(2521/6250)⟩,
    ⟨areaIndex (0,5,8),true,(410017/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(67229/200000)⟩,
    ⟨areaIndex (0,3,9),true,(360711/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(439279/1000000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 34,[48,
    28,
    23],⟨areaIndex (1,4,7),true,(210947/500000)⟩⟩,
    .regular ⟨.polynomial 37,[29,
    631,
    23],⟨areaIndex (1,7,8),true,(6673/15625)⟩⟩,
    .regular ⟨.polynomial 38,[30,
    28,
    23],⟨areaIndex (1,7,9),true,(78353/200000)⟩⟩,
    .regular ⟨.polynomial 39,[616,
    19,
    597],⟨areaIndex (2,5,8),true,(170217/500000)⟩⟩,
    .regular ⟨.polynomial 46,[609,
    46,
    598],⟨areaIndex (3,5,8),true,(286873/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[603,
    35,
    598],⟨areaIndex (4,6,8),true,(289283/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[600,
    20,
    599],⟨areaIndex (5,6,8),true,(170217/500000)⟩⟩,
    .regular ⟨.polynomial 42,[601,
    20,
    599],⟨areaIndex (5,7,8),true,(82439/250000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,7,8),true,(82439/250000)⟩,
    ⟨areaIndex (5,6,8),true,(170217/500000)⟩,
    ⟨areaIndex (4,6,8),true,(289283/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(286873/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(170217/500000)⟩,
    ⟨areaIndex (1,7,9),true,(78353/200000)⟩,
    ⟨areaIndex (1,7,8),true,(6673/15625)⟩,
    ⟨areaIndex (1,4,7),true,(210947/500000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 5,[686,
    2,
    28,
    638,
    661],⟨areaIndex (1,4,6),true,(6881/50000)⟩⟩,
    .regular ⟨.polynomial 6,[688,
    55,
    687,
    13,
    666],⟨areaIndex (0,1,8),true,(30773/250000)⟩⟩,
    .regular ⟨.polynomial 7,[688,
    3,
    29,
    640,
    641],⟨areaIndex (0,6,8),true,(61089/500000)⟩⟩,
    .regular ⟨.polynomial 7,[689,
    4,
    30,
    641,
    664],⟨areaIndex (1,5,6),true,(78801/500000)⟩⟩,
    .regular ⟨.polynomial 8,[684,
    619,
    15,
    636,
    627],⟨areaIndex (0,3,7),true,(64213/500000)⟩⟩,
    .regular ⟨.polynomial 44,[19,
    615,
    30,
    623,
    81],⟨areaIndex (0,4,9),true,(75077/500000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    616,
    31,
    624,
    605],⟨areaIndex (3,5,9),true,(100879/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[23,
    622,
    2,
    627,
    681],⟨areaIndex (3,4,7),true,(671/6250)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,4,7),true,(671/6250)⟩,
    ⟨areaIndex (3,5,9),true,(100879/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(75077/500000)⟩,
    ⟨areaIndex (0,3,7),true,(64213/500000)⟩,
    ⟨areaIndex (1,5,6),true,(78801/500000)⟩,
    ⟨areaIndex (0,6,8),true,(61089/500000)⟩,
    ⟨areaIndex (0,1,8),true,(30773/250000)⟩,
    ⟨areaIndex (1,4,6),true,(6881/50000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 11,[661,
    0,
    15,
    640,
    656],⟨areaIndex (2,4,7),true,(105103/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[19,
    641,
    662,
    107,
    666],⟨areaIndex (2,5,7),true,(53879/500000)⟩⟩,
    .regular ⟨.polynomial 47,[51,
    625,
    18,
    642,
    658],⟨areaIndex (2,3,8),true,(93817/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[664,
    626,
    17,
    643,
    634],⟨areaIndex (1,3,7),true,(134561/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[665,
    627,
    18,
    644,
    660],⟨areaIndex (2,7,8),true,(1291/12500)⟩⟩,
    .regular ⟨.polynomial 45,[50,
    14,
    651,
    639,
    652],⟨areaIndex (2,6,8),true,(33917/250000)⟩⟩,
    .regular ⟨.polynomial 16,[646,
    14,
    4,
    629,
    637],⟨areaIndex (3,5,7),true,(283/2500)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [24,
    660] ⟨areaIndex (1,2,3),true,(7679/62500)⟩]
def state76 : List Endpoint := [⟨areaIndex (1,2,3),true,(7679/62500)⟩,
    ⟨areaIndex (3,5,7),true,(283/2500)⟩,
    ⟨areaIndex (2,6,8),true,(33917/250000)⟩,
    ⟨areaIndex (2,7,8),true,(1291/12500)⟩,
    ⟨areaIndex (1,3,7),true,(134561/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(93817/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(53879/500000)⟩,
    ⟨areaIndex (2,4,7),true,(105103/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    635] ⟨areaIndex (3,4,6),true,(78073/500000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[693,
    116,
    44,
    692,
    11,
    635,
    627],⟨areaIndex (4,6,9),true,(25821/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[690,
    53,
    44,
    693,
    707,
    2,
    27],⟨areaIndex (1,2,6),true,(8463/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[691,
    54,
    45,
    694,
    704,
    7,
    24],⟨areaIndex (1,6,7),true,(18237/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[689,
    51,
    682,
    48,
    34,
    638,
    53],⟨areaIndex (3,6,9),true,(136877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[685,
    623,
    679,
    46,
    707,
    17,
    659],⟨areaIndex (1,6,9),true,(25139/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[686,
    624,
    680,
    47,
    17,
    7,
    637],⟨areaIndex (3,7,9),true,(49753/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[678,
    649,
    19,
    4,
    31,
    12,
    26],⟨areaIndex (3,6,8),true,(163569/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,6,8),true,(163569/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(49753/500000)⟩,
    ⟨areaIndex (1,6,9),true,(25139/250000)⟩,
    ⟨areaIndex (3,6,9),true,(136877/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(18237/125000)⟩,
    ⟨areaIndex (1,2,6),true,(8463/62500)⟩,
    ⟨areaIndex (4,6,9),true,(25821/250000)⟩,
    ⟨areaIndex (3,4,6),true,(78073/500000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[679,
    650,
    20,
    5,
    31,
    15,
    635],⟨areaIndex (4,6,7),true,(138399/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[680,
    651,
    21,
    6,
    31,
    12,
    25],⟨areaIndex (6,7,8),true,(47049/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[681,
    652,
    22,
    7,
    31,
    45,
    47],⟨areaIndex (6,7,9),true,(145331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[679,
    13,
    665,
    8,
    715,
    45,
    40],⟨areaIndex (0,4,6),true,(173643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[680,
    14,
    666,
    9,
    715,
    45,
    40],⟨areaIndex (0,5,6),true,(94853/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[675,
    5,
    667,
    678,
    49,
    43,
    687],⟨areaIndex (0,6,9),true,(130847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[649,
    636,
    643,
    648,
    45,
    701,
    42],⟨areaIndex (0,5,9),true,(224021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[650,
    637,
    644,
    649,
    664,
    659,
    17],⟨areaIndex (2,6,9),true,(25357/250000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,6,9),true,(25357/250000)⟩,
    ⟨areaIndex (0,5,9),true,(224021/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(130847/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(94853/500000)⟩,
    ⟨areaIndex (0,4,6),true,(173643/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145331/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(47049/250000)⟩,
    ⟨areaIndex (4,6,7),true,(138399/1000000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[637,
    633,
    634,
    54,
    719,
    718,
    30],⟨areaIndex (0,1,9),true,(50269/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,7,false⟩,[638,
    634,
    635,
    55,
    23,
    72,
    20],⟨areaIndex (2,7,9),true,(19749/200000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    715,
    662],⟨areaIndex (0,2,4),true,(359643/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[6,
    716,
    661],⟨areaIndex (0,2,5),true,(187853/500000)⟩⟩,
    .regular ⟨.polynomial 24,[8,
    711,
    19],⟨areaIndex (0,3,4),true,(422789/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[8,
    712,
    136],⟨areaIndex (0,3,5),true,(109821/250000)⟩⟩,
    .regular ⟨.polynomial 26,[713,
    8,
    17],⟨areaIndex (0,3,9),true,(90181/250000)⟩⟩,
    .regular ⟨.polynomial 27,[697,
    33,
    645],⟨areaIndex (0,4,8),true,(168077/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,4,8),true,(168077/500000)⟩,
    ⟨areaIndex (0,3,9),true,(90181/250000)⟩,
    ⟨areaIndex (0,3,5),true,(109821/250000)⟩,
    ⟨areaIndex (0,3,4),true,(422789/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(187853/500000)⟩,
    ⟨areaIndex (0,2,4),true,(359643/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(19749/200000)⟩,
    ⟨areaIndex (0,1,9),true,(50269/500000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 28,[698,
    9,
    642],⟨areaIndex (0,5,8),true,(410021/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[703,
    38,
    15],⟨areaIndex (0,7,8),true,(201687/500000)⟩⟩,
    .regular ⟨.polynomial 30,[38,
    23,
    668],⟨areaIndex (1,2,5),true,(38601/100000)⟩⟩,
    .regular ⟨.polynomial 31,[24,
    21,
    11],⟨areaIndex (1,2,9),true,(21087/62500)⟩⟩,
    .regular ⟨.polynomial 33,[693,
    682,
    20],⟨areaIndex (1,3,8),true,(349569/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[44,
    25,
    20],⟨areaIndex (1,4,7),true,(84383/200000)⟩⟩,
    .regular ⟨.polynomial 37,[26,
    684,
    20],⟨areaIndex (1,7,8),true,(106773/250000)⟩⟩,
    .regular ⟨.polynomial 38,[27,
    25,
    20],⟨areaIndex (1,7,9),true,(391783/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (1,7,9),true,(391783/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(106773/250000)⟩,
    ⟨areaIndex (1,4,7),true,(84383/200000)⟩,
    ⟨areaIndex (1,3,8),true,(349569/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(21087/62500)⟩,
    ⟨areaIndex (1,2,5),true,(38601/100000)⟩,
    ⟨areaIndex (0,7,8),true,(201687/500000)⟩,
    ⟨areaIndex (0,5,8),true,(410021/1000000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 46,[661,
    41,
    650],⟨areaIndex (3,5,8),true,(286879/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[655,
    31,
    650],⟨areaIndex (4,6,8),true,(72321/250000)⟩⟩,
    .regular ⟨.polynomial 5,[736,
    0,
    22,
    688,
    711],⟨areaIndex (1,4,6),true,(68811/500000)⟩⟩,
    .regular ⟨.polynomial 6,[738,
    48,
    737,
    10,
    716],⟨areaIndex (0,1,8),true,(123093/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[738,
    53,
    23,
    690,
    691],⟨areaIndex (0,6,8),true,(6109/50000)⟩⟩,
    .regular ⟨.polynomial 7,[739,
    54,
    24,
    691,
    714],⟨areaIndex (1,5,6),true,(157603/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[734,
    669,
    12,
    686,
    677],⟨areaIndex (0,3,7),true,(128429/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[16,
    665,
    24,
    673,
    131],⟨areaIndex (0,4,9),true,(150159/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,4,9),true,(150159/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(128429/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(157603/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(6109/50000)⟩,
    ⟨areaIndex (0,1,8),true,(123093/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(68811/500000)⟩,
    ⟨areaIndex (4,6,8),true,(72321/250000)⟩,
    ⟨areaIndex (3,5,8),true,(286879/1000000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 44,[17,
    666,
    25,
    674,
    655],⟨areaIndex (3,5,9),true,(50441/500000)⟩⟩,
    .regular ⟨.polynomial 9,[20,
    672,
    2,
    677,
    731],⟨areaIndex (3,4,7),true,(107363/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[711,
    0,
    12,
    690,
    706],⟨areaIndex (2,4,7),true,(26277/250000)⟩⟩,
    .regular ⟨.polynomial 43,[16,
    691,
    712,
    157,
    716],⟨areaIndex (2,5,7),true,(107759/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[44,
    675,
    15,
    692,
    708],⟨areaIndex (2,3,8),true,(93819/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[714,
    676,
    14,
    693,
    684],⟨areaIndex (1,3,7),true,(67283/500000)⟩⟩,
    .regular ⟨.polynomial 12,[715,
    677,
    15,
    694,
    710],⟨areaIndex (2,7,8),true,(25821/250000)⟩⟩,
    .regular ⟨.polynomial 45,[44,
    64,
    701,
    689,
    702],⟨areaIndex (2,6,8),true,(135669/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (2,6,8),true,(135669/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(25821/250000)⟩,
    ⟨areaIndex (1,3,7),true,(67283/500000)⟩,
    ⟨areaIndex (2,3,8),true,(93819/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(107759/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(26277/250000)⟩,
    ⟨areaIndex (3,4,7),true,(107363/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(50441/500000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 16,[696,
    64,
    4,
    679,
    687],⟨areaIndex (3,5,7),true,(113201/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [21,
    710] ⟨areaIndex (1,2,3),true,(24573/200000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [16,
    685] ⟨areaIndex (3,4,6),true,(156147/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[743,
    166,
    38,
    742,
    11,
    685,
    677],⟨areaIndex (4,6,9),true,(20657/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[740,
    47,
    38,
    743,
    757,
    2,
    24],⟨areaIndex (1,2,6),true,(135409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[741,
    48,
    39,
    744,
    754,
    7,
    21],⟨areaIndex (1,6,7),true,(1459/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[739,
    45,
    732,
    42,
    31,
    688,
    47],⟨areaIndex (3,6,9),true,(68441/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[726,
    697,
    17,
    2,
    26,
    10,
    22],⟨areaIndex (3,6,8),true,(163573/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,6,8),true,(163573/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(68441/500000)⟩,
    ⟨areaIndex (1,6,7),true,(1459/10000)⟩,
    ⟨areaIndex (1,2,6),true,(135409/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(20657/200000)⟩,
    ⟨areaIndex (3,4,6),true,(156147/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(24573/200000)⟩,
    ⟨areaIndex (3,5,7),true,(113201/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[727,
    698,
    18,
    3,
    26,
    13,
    683],⟨areaIndex (4,6,7),true,(69201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[728,
    699,
    19,
    4,
    26,
    10,
    73],⟨areaIndex (6,7,8),true,(94101/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[729,
    700,
    20,
    5,
    26,
    40,
    95],⟨areaIndex (6,7,9),true,(29067/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[727,
    11,
    713,
    6,
    763,
    40,
    35],⟨areaIndex (0,4,6),true,(86823/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[728,
    12,
    714,
    7,
    763,
    40,
    35],⟨areaIndex (0,5,6),true,(189707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[723,
    5,
    715,
    726,
    44,
    38,
    735],⟨areaIndex (0,6,9),true,(130849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[697,
    684,
    691,
    696,
    40,
    749,
    37],⟨areaIndex (0,5,9),true,(112011/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[684,
    680,
    681,
    101,
    766,
    765,
    27],⟨areaIndex (0,1,9),true,(100539/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,1,9),true,(100539/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(112011/500000)⟩,
    ⟨areaIndex (0,6,9),true,(130849/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(189707/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(86823/500000)⟩,
    ⟨areaIndex (6,7,9),true,(29067/200000)⟩,
    ⟨areaIndex (6,7,8),true,(94101/500000)⟩,
    ⟨areaIndex (4,6,7),true,(69201/500000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 22,[4,
    761,
    708],⟨areaIndex (0,2,4),true,(179823/500000)⟩⟩,
    .regular ⟨.polynomial 23,[4,
    762,
    707],⟨areaIndex (0,2,5),true,(375707/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    757,
    15],⟨areaIndex (0,3,4),true,(422793/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[6,
    758,
    182],⟨areaIndex (0,3,5),true,(87857/200000)⟩⟩,
    .regular ⟨.polynomial 26,[759,
    6,
    13],⟨areaIndex (0,3,9),true,(360731/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[743,
    29,
    691],⟨areaIndex (0,4,8),true,(336159/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[744,
    7,
    688],⟨areaIndex (0,5,8),true,(205011/500000)⟩⟩,
    .regular ⟨.polynomial 29,[749,
    34,
    13],⟨areaIndex (0,7,8),true,(201691/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,7,8),true,(201691/500000)⟩,
    ⟨areaIndex (0,5,8),true,(205011/500000)⟩,
    ⟨areaIndex (0,4,8),true,(336159/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(360731/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(87857/200000)⟩,
    ⟨areaIndex (0,3,4),true,(422793/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(375707/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(179823/500000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 31,[19,
    66,
    56],⟨areaIndex (1,2,9),true,(337393/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[738,
    727,
    17],⟨areaIndex (1,3,8),true,(349573/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[39,
    20,
    17],⟨areaIndex (1,4,7),true,(105481/250000)⟩⟩,
    .regular ⟨.polynomial 37,[21,
    729,
    17],⟨areaIndex (1,7,8),true,(213551/500000)⟩⟩,
    .regular ⟨.polynomial 38,[22,
    70,
    17],⟨areaIndex (1,7,9),true,(391791/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[706,
    36,
    695],⟨areaIndex (3,5,8),true,(143441/500000)⟩⟩,
    .regular ⟨.polynomial 40,[700,
    26,
    695],⟨areaIndex (4,6,8),true,(57857/200000)⟩⟩,
    .regular ⟨.polynomial 5,[781,
    0,
    19,
    733,
    756],⟨areaIndex (1,4,6),true,(137623/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (1,4,6),true,(137623/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(57857/200000)⟩,
    ⟨areaIndex (3,5,8),true,(143441/500000)⟩,
    ⟨areaIndex (1,7,9),true,(391791/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(213551/500000)⟩,
    ⟨areaIndex (1,4,7),true,(105481/250000)⟩,
    ⟨areaIndex (1,3,8),true,(349573/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(337393/1000000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 7,[782,
    97,
    19,
    734,
    757],⟨areaIndex (1,5,6),true,(39401/250000)⟩⟩,
    .regular ⟨.polynomial 8,[777,
    712,
    9,
    729,
    720],⟨areaIndex (0,3,7),true,(8027/62500)⟩⟩,
    .regular ⟨.polynomial 44,[13,
    708,
    19,
    716,
    174],⟨areaIndex (0,4,9),true,(150161/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[14,
    709,
    20,
    717,
    698],⟨areaIndex (3,5,9),true,(25221/250000)⟩⟩,
    .regular ⟨.polynomial 9,[17,
    715,
    2,
    720,
    774],⟨areaIndex (3,4,7),true,(26841/250000)⟩⟩,
    .regular ⟨.polynomial 11,[754,
    0,
    10,
    733,
    749],⟨areaIndex (2,4,7),true,(10511/100000)⟩⟩,
    .regular ⟨.polynomial 47,[36,
    717,
    12,
    734,
    750],⟨areaIndex (2,3,8),true,(4691/50000)⟩⟩,
    .regular ⟨.polynomial 12,[756,
    718,
    11,
    735,
    726],⟨areaIndex (1,3,7),true,(134569/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (1,3,7),true,(134569/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(4691/50000)⟩,
    ⟨areaIndex (2,4,7),true,(10511/100000)⟩,
    ⟨areaIndex (3,4,7),true,(26841/250000)⟩,
    ⟨areaIndex (3,5,9),true,(25221/250000)⟩,
    ⟨areaIndex (0,4,9),true,(150161/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(8027/62500)⟩,
    ⟨areaIndex (1,5,6),true,(39401/250000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 45,[35,
    105,
    742,
    730,
    743],⟨areaIndex (2,6,8),true,(13567/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[781,
    204,
    28,
    780,
    6,
    723,
    715],⟨areaIndex (4,6,9),true,(51643/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[778,
    35,
    28,
    781,
    791,
    2,
    13],⟨areaIndex (1,6,7),true,(72951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[776,
    34,
    769,
    31,
    22,
    725,
    84],⟨areaIndex (3,6,9),true,(34221/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,3,7,true⟩,[772,
    710,
    766,
    29,
    10,
    43,
    723],⟨areaIndex (3,7,9),true,(99507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[764,
    735,
    12,
    40,
    19,
    6,
    15],⟨areaIndex (3,6,8),true,(81787/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[765,
    736,
    13,
    41,
    19,
    8,
    721],⟨areaIndex (4,6,7),true,(34601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[763,
    6,
    749,
    42,
    799,
    30,
    25],⟨areaIndex (0,4,6),true,(173647/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,4,6),true,(173647/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(34601/250000)⟩,
    ⟨areaIndex (3,6,8),true,(81787/500000)⟩,
    ⟨areaIndex (3,7,9),true,(99507/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(34221/250000)⟩,
    ⟨areaIndex (1,6,7),true,(72951/500000)⟩,
    ⟨areaIndex (4,6,9),true,(51643/500000)⟩,
    ⟨areaIndex (2,6,8),true,(13567/100000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[764,
    7,
    750,
    43,
    799,
    30,
    25],⟨areaIndex (0,5,6),true,(47427/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[759,
    3,
    751,
    762,
    33,
    28,
    771],⟨areaIndex (0,6,9),true,(130851/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[733,
    720,
    727,
    732,
    30,
    785,
    27],⟨areaIndex (0,5,9),true,(224023/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[3,
    796,
    743],⟨areaIndex (0,2,4),true,(359647/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[3,
    797,
    742],⟨areaIndex (0,2,5),true,(93927/250000)⟩⟩,
    .regular ⟨.polynomial 48,[798,
    3,
    85],⟨areaIndex (0,2,9),true,(325279/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    793,
    51],⟨areaIndex (0,3,4),true,(211397/500000)⟩⟩,
    .regular ⟨.polynomial 25,[6,
    794,
    218],⟨areaIndex (0,3,5),true,(219643/500000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,3,5),true,(219643/500000)⟩,
    ⟨areaIndex (0,3,4),true,(211397/500000)⟩,
    ⟨areaIndex (0,2,9),true,(325279/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(93927/250000)⟩,
    ⟨areaIndex (0,2,4),true,(359647/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(224023/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(130851/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(47427/250000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.polynomial 26,[795,
    6,
    12],⟨areaIndex (0,3,9),true,(72147/200000)⟩⟩,
    .regular ⟨.polynomial 27,[779,
    22,
    727],⟨areaIndex (0,4,8),true,(336161/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[780,
    7,
    724],⟨areaIndex (0,5,8),true,(410023/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[772,
    761,
    13],⟨areaIndex (1,3,8),true,(174787/500000)⟩⟩,
    .regular ⟨.polynomial 34,[28,
    17,
    13],⟨areaIndex (1,4,7),true,(421929/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[738,
    25,
    727],⟨areaIndex (3,5,8),true,(71721/250000)⟩⟩,
    .regular ⟨.polynomial 40,[732,
    20,
    727],⟨areaIndex (4,6,8),true,(144643/500000)⟩⟩,
    .regular ⟨.polynomial 44,[6,
    737,
    12,
    745,
    203],⟨areaIndex (0,4,9),true,(75081/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,4,9),true,(75081/500000)⟩,
    ⟨areaIndex (4,6,8),true,(144643/500000)⟩,
    ⟨areaIndex (3,5,8),true,(71721/250000)⟩,
    ⟨areaIndex (1,4,7),true,(421929/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(174787/500000)⟩,
    ⟨areaIndex (0,5,8),true,(410023/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(336161/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(72147/200000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 44,[7,
    738,
    13,
    746,
    727],⟨areaIndex (3,5,9),true,(20177/200000)⟩⟩,
    .regular ⟨.polynomial 9,[10,
    744,
    31,
    749,
    803],⟨areaIndex (3,4,7),true,(21473/200000)⟩⟩,
    .regular ⟨.polynomial 11,[783,
    0,
    5,
    762,
    778],⟨areaIndex (2,4,7),true,(105111/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[65,
    746,
    7,
    763,
    779],⟨areaIndex (2,3,8),true,(93821/1000000)⟩⟩,
    .support 49 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [14,
    804] ⟨areaIndex (0,2,3),true,(125573/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[802,
    22,
    795,
    21,
    12,
    751,
    24],⟨areaIndex (3,6,9),true,(27377/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,3,false⟩,[801,
    740,
    792,
    6,
    1,
    712,
    2],⟨areaIndex (2,3,9),true,(13147/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[790,
    761,
    38,
    66,
    11,
    3,
    9],⟨areaIndex (3,6,8),true,(20447/125000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (3,6,8),true,(20447/125000)⟩,
    ⟨areaIndex (2,3,9),true,(13147/125000)⟩,
    ⟨areaIndex (3,6,9),true,(27377/200000)⟩,
    ⟨areaIndex (0,2,3),true,(125573/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(93821/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(105111/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(21473/200000)⟩,
    ⟨areaIndex (3,5,9),true,(20177/200000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[791,
    762,
    39,
    67,
    11,
    5,
    747],⟨areaIndex (4,6,7),true,(27681/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[789,
    32,
    775,
    68,
    825,
    21,
    15],⟨areaIndex (0,4,6),true,(10853/62500)⟩⟩,
    .regular ⟨.polynomial 22,[0,
    819,
    766],⟨areaIndex (0,2,4),true,(11239/31250)⟩⟩,
    .regular ⟨.polynomial 26,[814,
    25,
    5],⟨areaIndex (0,3,9),true,(11273/31250)⟩⟩,
    .regular ⟨.polynomial 27,[798,
    12,
    746],⟨areaIndex (0,4,8),true,(168081/500000)⟩⟩,
    .regular ⟨.polynomial 33,[790,
    779,
    5],⟨areaIndex (1,3,8),true,(43697/125000)⟩⟩,
    .regular ⟨.polynomial 46,[755,
    13,
    744],⟨areaIndex (3,5,8),true,(57377/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[812,
    6,
    805,
    5,
    3,
    761,
    34],⟨areaIndex (3,6,9),true,(68443/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (3,6,9),true,(68443/500000)⟩,
    ⟨areaIndex (3,5,8),true,(57377/200000)⟩,
    ⟨areaIndex (1,3,8),true,(43697/125000)⟩,
    ⟨areaIndex (0,4,8),true,(168081/500000)⟩,
    ⟨areaIndex (0,3,9),true,(11273/31250)⟩,
    ⟨areaIndex (0,2,4),true,(11239/31250)⟩,
    ⟨areaIndex (0,4,6),true,(10853/62500)⟩,
    ⟨areaIndex (4,6,7),true,(27681/200000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 26,[819,
    30,
    0],⟨areaIndex (0,3,9),true,(360737/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,3,9),true,(360737/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def bounds : List Endpoint := state93

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage34Coordinates.final_holds S ht hg
  have hs := Context12.facts_hold S ht hg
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
  exact h94

theorem bound1150 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (2,5,8),true,(170217/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1153 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (5,6,8),true,(170217/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1181 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,6,9),true,(25139/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1249 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,2,3),true,(24573/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1252 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,2,6),true,(135409/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1269 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,1,9),true,(100539/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,2,9),true,(337393/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1328 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,5,6),true,(47427/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1329 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,6,9),true,(130851/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1330 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,5,9),true,(224023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1333 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,2,5),true,(93927/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1335 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,2,9),true,(325279/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1337 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,3,5),true,(219643/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1343 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,5,8),true,(410023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (4,6,8),true,(144643/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1375 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (2,3,9),true,(13147/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1380 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,4,6),true,(10853/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1382 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,2,4),true,(11239/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1387 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,4,8),true,(168081/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1393 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,3,8),true,(43697/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1400 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (3,5,8),true,(57377/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1406 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (0,3,9),true,(360737/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Areas
