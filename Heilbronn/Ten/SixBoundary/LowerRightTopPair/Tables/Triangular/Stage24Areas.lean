module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 24 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Areas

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

theorem previous23 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(213729804887/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (213729804887/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(650443597/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (650443597/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(291363/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1180 S ht (previous23 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(132133291527/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (132133291527/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(9513578023/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (9513578023/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(43209089/62500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (43209089/62500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(106363536141/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (106363536141/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(19837/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1447 S ht (previous23 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(174469/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1440 S ht (previous23 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(383621/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1421 S ht (previous23 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(21637/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (21637/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(231113/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (231113/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(196183/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1185 S ht (previous23 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(64387544209/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (64387544209/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(5306/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1186 S ht (previous23 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(111250234979/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (111250234979/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(83203/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1441 S ht (previous23 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(91919/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1188 S ht (previous23 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(41087519051/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (41087519051/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(389811/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1337 S ht (previous23 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(84217/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1301 S ht (previous23 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(345673/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (345673/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301383/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound470 S ht (previous23 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(114923/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1393 S ht (previous23 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(188247/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound279 S ht (previous23 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(2449/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1085 S ht (previous23 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(39769/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound854 S ht (previous23 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(259221/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (259221/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(73957/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound401 S ht (previous23 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(365875556401/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (365875556401/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(301383/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound472 S ht (previous23 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(105363/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1169 S ht (previous23 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(113967/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1243 S ht (previous23 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(181547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1445 S ht (previous23 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(150857/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1448 S ht (previous23 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(96391/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1199 S ht (previous23 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(64341539/160000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (64341539/160000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(70213/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1117 S ht (previous23 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(5077353147/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (5077353147/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(44037748149/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,8,9) true false [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12])] (44037748149/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(17407655993/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (17407655993/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(294941/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1399 S ht (previous23 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(280433/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound1256 S ht (previous23 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    ⟨areaIndex (4,7,8),true,(280433/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(294941/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(17407655993/62500000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(44037748149/200000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(5077353147/12500000000)⟩,
    ⟨areaIndex (3,4,8),true,(70213/250000)⟩,
    ⟨areaIndex (3,4,7),false,(64341539/160000000)⟩,
    ⟨areaIndex (2,7,8),true,(96391/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(150857/500000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(181547/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(113967/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(105363/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(301383/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(365875556401/500000000000)⟩,
    ⟨areaIndex (1,4,7),true,(73957/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(259221/500000)⟩,
    ⟨areaIndex (1,4,5),true,(39769/125000)⟩,
    ⟨areaIndex (1,3,9),true,(2449/20000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,4),true,(188247/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(114923/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(301383/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(345673/500000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(84217/250000)⟩,
    ⟨areaIndex (0,7,8),true,(389811/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(41087519051/62500000000)⟩,
    ⟨areaIndex (0,4,8),true,(91919/250000)⟩,
    ⟨areaIndex (0,4,7),true,(83203/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(111250234979/200000000000)⟩,
    ⟨areaIndex (0,3,9),true,(5306/15625)⟩,
    ⟨areaIndex (0,3,8),false,(64387544209/100000000000)⟩,
    ⟨areaIndex (0,3,8),true,(196183/500000)⟩,
    ⟨areaIndex (0,3,7),false,(231113/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(21637/25000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(383621/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(174469/500000)⟩,
    ⟨areaIndex (0,2,8),true,(19837/50000)⟩,
    ⟨areaIndex (0,2,7),false,(106363536141/250000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(43209089/62500000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,4),false,(9513578023/12500000000)⟩,
    ⟨areaIndex (0,1,9),false,(132133291527/250000000000)⟩,
    ⟨areaIndex (0,1,9),true,(291363/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(650443597/1000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(213729804887/500000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨7,0,1,2,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨8,0,2,4,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨8,0,3,4,9⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨8,0,4,7,9⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨4,2,3,8,9⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def terms14 : SignedPoly := [((-1),[(1,4,8)]),
    ((1),[(0,1,4)]),
    ((-93/125),[])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (1,8,4,0)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(4,5,8)]),
    ((-1),[(1,5,8)]),
    ((-93/125),[])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,5,1)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(5,6,8)]),
    ((1),[(4,5,8)]),
    ((-279/625),[])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (5,6,8,4)) (ps := [9]) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(0,1,9),
    (0,3,9)]),
    ((-1023/1000),[(0,1,9)]),
    ((1023/1000),[(0,1,3)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,1,6,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,2,6,8)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,2,6,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,3,4,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,3,6,8)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (0,3,6,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,4,6,7)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (0,4,8,9)
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .affine (0,6,7,8)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (0,6,7,9)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,2,5,6)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,4,5,6)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,5,6,7)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (2,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (3,4,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (4,6,8,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .affine (4,7,8,9)
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨8,1,4,5,7⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause41 : Clause := [(relation41.index facts false).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel)

def relation42 : Relation := .affine (0,1,4,6)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def terms43 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause43 : Clause := [(terms43.index facts).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨4,1,2,5,8⟩
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .plucker ⟨2,1,3,4,5⟩
def clause46 : Clause := [(relation46.index facts true).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel)

def relation47 : Relation := .plucker ⟨8,1,2,4,5⟩
def clause47 : Clause := [(relation47.index facts false).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel)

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
    clause47]

def steps0 : List Step := [.regular ⟨.polynomial 0,[75,
    74,
    29],⟨areaIndex (0,4,6),false,(12073/50000)⟩⟩,
    .regular ⟨.polynomial 1,[77,
    18,
    64,
    39,
    65],⟨areaIndex (1,2,8),true,(107793/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[75,
    19,
    46,
    40,
    66],⟨areaIndex (1,7,8),true,(53139/500000)⟩⟩,
    .regular ⟨.polynomial 3,[77,
    8,
    49,
    32,
    2],⟨areaIndex (1,6,8),true,(74709/500000)⟩⟩,
    .regular ⟨.polynomial 4,[69,
    14,
    48,
    25,
    61],⟨areaIndex (2,7,8),true,(97141/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[68,
    7,
    47,
    24,
    54],⟨areaIndex (2,8,9),true,(98807/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[67,
    52,
    64,
    56,
    61],⟨areaIndex (0,4,6),true,(21703/200000)⟩⟩,
    .regular ⟨.polynomial 7,[63,
    9,
    49,
    22,
    56],⟨areaIndex (3,8,9),true,(95237/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,8,9),true,(95237/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21703/200000)⟩,
    ⟨areaIndex (2,8,9),true,(98807/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97141/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(74709/500000)⟩,
    ⟨areaIndex (1,7,8),true,(53139/500000)⟩,
    ⟨areaIndex (1,2,8),true,(107793/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(12073/50000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[62,
    10,
    50,
    21,
    17],⟨areaIndex (0,4,9),true,(45677/250000)⟩⟩,
    .regular ⟨.polynomial 9,[53,
    11,
    51,
    13,
    58],⟨areaIndex (7,8,9),true,(2963/31250)⟩⟩,
    .regular ⟨.polynomial 10,[46,
    18,
    41,
    25,
    37],⟨areaIndex (3,4,5),true,(73017/500000)⟩⟩,
    .regular ⟨.polynomial 11,[47,
    21,
    44,
    26,
    27],⟨areaIndex (1,3,8),true,(54243/500000)⟩⟩,
    .regular ⟨.polynomial 12,[43,
    16,
    40,
    20,
    39],⟨areaIndex (4,5,7),true,(5629/40000)⟩⟩,
    .regular ⟨.polynomial 13,[35,
    15,
    32,
    26,
    27],⟨areaIndex (2,4,9),true,(55323/500000)⟩⟩,
    .regular ⟨.polynomial 14,[89],⟨areaIndex (1,4,8),true,(15827/50000)⟩⟩,
    .regular ⟨.polynomial 15,[22],⟨areaIndex (1,5,8),true,(465477/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,5,8),true,(465477/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(15827/50000)⟩,
    ⟨areaIndex (2,4,9),true,(55323/500000)⟩,
    ⟨areaIndex (4,5,7),true,(5629/40000)⟩,
    ⟨areaIndex (1,3,8),true,(54243/500000)⟩,
    ⟨areaIndex (3,4,5),true,(73017/500000)⟩,
    ⟨areaIndex (7,8,9),true,(2963/31250)⟩,
    ⟨areaIndex (0,4,9),true,(45677/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 16,[23],⟨areaIndex (5,6,8),true,(167877/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [88,
    70] ⟨areaIndex (0,1,3),true,(26587/200000)⟩,
    .support 18 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [57,
    48] ⟨areaIndex (1,2,4),true,(74323/500000)⟩,
    .support 19 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [4,
    33] ⟨areaIndex (1,3,4),true,(38171/200000)⟩,
    .support 20 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [45,
    50] ⟨areaIndex (1,4,7),true,(74323/500000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [40,
    35] ⟨areaIndex (2,3,4),true,(45479/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[97,
    51,
    15,
    96,
    85,
    20,
    41],⟨areaIndex (2,6,8),true,(212847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[98,
    52,
    16,
    97,
    85,
    60,
    9],⟨areaIndex (2,6,9),true,(6543/40000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,6,9),true,(6543/40000)⟩,
    ⟨areaIndex (2,6,8),true,(212847/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(45479/250000)⟩,
    ⟨areaIndex (1,4,7),true,(74323/500000)⟩,
    ⟨areaIndex (1,3,4),true,(38171/200000)⟩,
    ⟨areaIndex (1,2,4),true,(74323/500000)⟩,
    ⟨areaIndex (0,1,3),true,(26587/200000)⟩,
    ⟨areaIndex (5,6,8),true,(167877/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[99,
    53,
    17,
    98,
    80,
    12,
    39],⟨areaIndex (3,6,8),true,(51937/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[100,
    54,
    18,
    99,
    79,
    57,
    38],⟨areaIndex (3,6,9),true,(38531/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[101,
    55,
    19,
    100,
    70,
    23,
    30],⟨areaIndex (6,7,8),true,(102927/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[102,
    56,
    20,
    101,
    70,
    50,
    30],⟨areaIndex (6,7,9),true,(151379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[98,
    52,
    73,
    102,
    80,
    59,
    34],⟨areaIndex (4,5,6),true,(132617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[96,
    47,
    77,
    95,
    90,
    7,
    18],⟨areaIndex (3,4,6),true,(182821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[97,
    48,
    78,
    96,
    81,
    50,
    17],⟨areaIndex (4,6,7),true,(131679/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[90,
    43,
    79,
    89,
    107,
    72,
    70],⟨areaIndex (1,2,6),true,(115391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,6),true,(115391/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(131679/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(182821/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132617/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(151379/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(102927/500000)⟩,
    ⟨areaIndex (3,6,9),true,(38531/250000)⟩,
    ⟨areaIndex (3,6,8),true,(51937/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[91,
    44,
    80,
    90,
    105,
    65,
    57],⟨areaIndex (1,6,7),true,(115391/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,0,1,true⟩,[82,
    35,
    75,
    24,
    108,
    105],⟨areaIndex (0,1,9),false,(131721/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[83,
    36,
    76,
    25,
    16,
    14,
    22],⟨areaIndex (1,3,9),true,(123597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,4,8,false⟩,[65,
    6,
    61,
    64,
    62,
    42],⟨areaIndex (4,6,8),false,(259593/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[50,
    38,
    28,
    49,
    70,
    65,
    32],⟨areaIndex (1,6,9),true,(105917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[51,
    39,
    29,
    50,
    15,
    56],⟨areaIndex (2,4,9),true,(11073/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[52,
    40,
    30,
    51,
    8,
    43],⟨areaIndex (4,6,9),true,(109387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,0,4,false⟩,[3,
    39,
    41,
    0,
    38,
    88],⟨areaIndex (0,4,9),false,(465137/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,9),false,(465137/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109387/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(11073/100000)⟩,
    ⟨areaIndex (1,6,9),true,(105917/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(259593/500000)⟩,
    ⟨areaIndex (1,3,9),true,(123597/1000000)⟩,
    ⟨areaIndex (0,1,9),false,(131721/250000)⟩,
    ⟨areaIndex (1,6,7),true,(115391/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[4,
    40,
    42,
    1,
    21,
    8,
    38],⟨areaIndex (1,2,9),true,(116471/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[5,
    41,
    43,
    2,
    20,
    8,
    38],⟨areaIndex (1,7,9),true,(115499/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[116,
    87,
    5],⟨areaIndex (0,1,9),true,(291917/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[109,
    89,
    20],⟨areaIndex (0,2,8),true,(398847/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[110,
    89,
    20],⟨areaIndex (0,2,9),true,(13983/40000)⟩⟩,
    .regular ⟨.polynomial 25,[38,
    103,
    15],⟨areaIndex (0,3,4),true,(24021/62500)⟩⟩,
    .regular ⟨.polynomial 26,[104,
    92,
    21],⟨areaIndex (0,3,8),true,(98437/250000)⟩⟩,
    .regular ⟨.polynomial 27,[105,
    92,
    21],⟨areaIndex (0,3,9),true,(85031/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,9),true,(85031/250000)⟩,
    ⟨areaIndex (0,3,8),true,(98437/250000)⟩,
    ⟨areaIndex (0,3,4),true,(24021/62500)⟩,
    ⟨areaIndex (0,2,9),true,(13983/40000)⟩,
    ⟨areaIndex (0,2,8),true,(398847/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(291917/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(115499/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(116471/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 28,[41,
    95,
    17],⟨areaIndex (0,4,7),true,(166597/500000)⟩⟩,
    .regular ⟨.polynomial 29,[91,
    40,
    51],⟨areaIndex (0,4,8),true,(92177/250000)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    96,
    23],⟨areaIndex (0,7,8),true,(195927/500000)⟩⟩,
    .regular ⟨.polynomial 31,[98,
    96,
    23],⟨areaIndex (0,7,9),true,(337379/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[78,
    20,
    70],⟨areaIndex (1,2,5),true,(301391/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[79,
    82,
    24],⟨areaIndex (1,4,5),true,(318617/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[80,
    21,
    55],⟨areaIndex (1,5,7),true,(301391/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[49,
    17,
    57],⟨areaIndex (2,4,8),true,(302537/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,8),true,(302537/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(301391/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(318617/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301391/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(337379/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(195927/500000)⟩,
    ⟨areaIndex (0,4,8),true,(92177/250000)⟩,
    ⟨areaIndex (0,4,7),true,(166597/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 36,[48,
    69,
    58],⟨areaIndex (3,4,8),true,(281237/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[59,
    18,
    57],⟨areaIndex (4,6,8),true,(295387/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[60,
    61,
    48],⟨areaIndex (4,7,8),true,(17551/62500)⟩⟩,
    .regular ⟨.polynomial 1,[135,
    54,
    15,
    97,
    123],⟨areaIndex (1,2,8),true,(108417/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[133,
    55,
    9,
    98,
    124],⟨areaIndex (1,7,8),true,(106889/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[135,
    3,
    107,
    90,
    60],⟨areaIndex (1,6,8),true,(149589/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[127,
    72,
    11,
    83,
    119],⟨areaIndex (2,7,8),true,(6097/62500)⟩⟩,
    .regular ⟨.polynomial 5,[19,
    65,
    105,
    7,
    112],⟨areaIndex (2,8,9),true,(49611/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,8,9),true,(49611/500000)⟩,
    ⟨areaIndex (2,7,8),true,(6097/62500)⟩,
    ⟨areaIndex (1,6,8),true,(149589/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(106889/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(108417/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(17551/62500)⟩,
    ⟨areaIndex (4,6,8),true,(295387/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(281237/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 6,[18,
    110,
    122,
    14,
    119],⟨areaIndex (0,4,6),true,(3399/31250)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    67,
    107,
    8,
    114],⟨areaIndex (3,8,9),true,(95487/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    68,
    108,
    79,
    75],⟨areaIndex (0,4,9),true,(22867/125000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    69,
    109,
    8,
    116],⟨areaIndex (7,8,9),true,(2379/25000)⟩⟩,
    .regular ⟨.polynomial 10,[48,
    76,
    14,
    11,
    95],⟨areaIndex (3,4,5),true,(146711/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[49,
    79,
    102,
    12,
    85],⟨areaIndex (1,3,8),true,(54589/500000)⟩⟩,
    .regular ⟨.polynomial 12,[16,
    11,
    49,
    78,
    97],⟨areaIndex (4,5,7),true,(141163/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[49,
    73,
    15,
    84,
    85],⟨areaIndex (2,4,9),true,(110919/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,9),true,(110919/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(141163/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(54589/500000)⟩,
    ⟨areaIndex (3,4,5),true,(146711/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(2379/25000)⟩,
    ⟨areaIndex (0,4,9),true,(22867/125000)⟩,
    ⟨areaIndex (3,8,9),true,(95487/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(3399/31250)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [29,
    125] ⟨areaIndex (0,1,3),true,(33297/250000)⟩,
    .support 18 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [20,
    103] ⟨areaIndex (1,2,4),true,(2973/20000)⟩,
    .support 20 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [19,
    104] ⟨areaIndex (1,4,7),true,(2973/20000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [19,
    89] ⟨areaIndex (2,3,4),true,(45603/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[151,
    105,
    11,
    150,
    32,
    16,
    20],⟨areaIndex (2,6,8),true,(213837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[152,
    106,
    12,
    151,
    32,
    36,
    5],⟨areaIndex (2,6,9),true,(82127/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[153,
    107,
    13,
    152,
    31,
    8,
    21],⟨areaIndex (3,6,8),true,(52131/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[154,
    108,
    14,
    153,
    31,
    44,
    92],⟨areaIndex (3,6,9),true,(3091/20000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,9),true,(3091/20000)⟩,
    ⟨areaIndex (3,6,8),true,(52131/250000)⟩,
    ⟨areaIndex (2,6,9),true,(82127/500000)⟩,
    ⟨areaIndex (2,6,8),true,(213837/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(45603/250000)⟩,
    ⟨areaIndex (1,4,7),true,(2973/20000)⟩,
    ⟨areaIndex (1,2,4),true,(2973/20000)⟩,
    ⟨areaIndex (0,1,3),true,(33297/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[155,
    109,
    15,
    154,
    29,
    19,
    21],⟨areaIndex (6,7,8),true,(206727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[156,
    110,
    16,
    155,
    29,
    39,
    84],⟨areaIndex (6,7,9),true,(151893/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[48,
    45,
    127,
    156,
    134,
    28,
    88],⟨areaIndex (4,5,6),true,(132823/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[150,
    101,
    131,
    149,
    37,
    7,
    14],⟨areaIndex (3,4,6),true,(91739/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[151,
    102,
    132,
    150,
    35,
    104,
    13],⟨areaIndex (4,6,7),true,(131789/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[144,
    97,
    133,
    143,
    161,
    126,
    32],⟨areaIndex (1,2,6),true,(1803/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[145,
    98,
    134,
    144,
    159,
    119,
    31],⟨areaIndex (1,6,7),true,(1803/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[136,
    89,
    129,
    20,
    14,
    67,
    17],⟨areaIndex (1,3,9),true,(124129/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,3,9),true,(124129/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(1803/15625)⟩,
    ⟨areaIndex (1,2,6),true,(1803/15625)⟩,
    ⟨areaIndex (4,6,7),true,(131789/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(91739/500000)⟩,
    ⟨areaIndex (4,5,6),true,(132823/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(151893/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(206727/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[102,
    90,
    22,
    101,
    122,
    117,
    26],⟨areaIndex (1,6,9),true,(26489/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[103,
    91,
    23,
    102,
    13,
    33],⟨areaIndex (2,4,9),true,(13879/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[104,
    92,
    24,
    103,
    6,
    32],⟨areaIndex (4,6,9),true,(109639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[55,
    91,
    93,
    0,
    17,
    5,
    31],⟨areaIndex (1,2,9),true,(116873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[56,
    92,
    94,
    1,
    17,
    5,
    31],⟨areaIndex (1,7,9),true,(28973/250000)⟩⟩,
    .regular ⟨.polynomial 22,[167,
    138,
    4],⟨areaIndex (0,1,9),true,(72989/250000)⟩⟩,
    .regular ⟨.polynomial 23,[160,
    140,
    17],⟨areaIndex (0,2,8),true,(399837/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[161,
    140,
    17],⟨areaIndex (0,2,9),true,(175127/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,9),true,(175127/500000)⟩,
    ⟨areaIndex (0,2,8),true,(399837/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(72989/250000)⟩,
    ⟨areaIndex (1,7,9),true,(28973/250000)⟩,
    ⟨areaIndex (1,2,9),true,(116873/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109639/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(13879/125000)⟩,
    ⟨areaIndex (1,6,9),true,(26489/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 25,[31,
    154,
    12],⟨areaIndex (0,3,4),true,(192623/500000)⟩⟩,
    .regular ⟨.polynomial 26,[155,
    143,
    18],⟨areaIndex (0,3,8),true,(98631/250000)⟩⟩,
    .regular ⟨.polynomial 27,[156,
    143,
    18],⟨areaIndex (0,3,9),true,(6811/20000)⟩⟩,
    .regular ⟨.polynomial 28,[34,
    146,
    14],⟨areaIndex (0,4,7),true,(333557/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[142,
    33,
    102],⟨areaIndex (0,4,8),true,(46117/125000)⟩⟩,
    .regular ⟨.polynomial 30,[148,
    147,
    20],⟨areaIndex (0,7,8),true,(392727/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[149,
    147,
    20],⟨areaIndex (0,7,9),true,(337893/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[129,
    17,
    121],⟨areaIndex (1,2,5),true,(18837/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,2,5),true,(18837/62500)⟩,
    ⟨areaIndex (0,7,9),true,(337893/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(392727/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(46117/125000)⟩,
    ⟨areaIndex (0,4,7),true,(333557/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(6811/20000)⟩,
    ⟨areaIndex (0,3,8),true,(98631/250000)⟩,
    ⟨areaIndex (0,3,4),true,(192623/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 33,[130,
    133,
    21],⟨areaIndex (1,4,5),true,(318823/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[131,
    18,
    106],⟨areaIndex (1,5,7),true,(18837/62500)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    16,
    108],⟨areaIndex (2,4,8),true,(151627/500000)⟩⟩,
    .regular ⟨.polynomial 36,[41,
    120,
    109],⟨areaIndex (3,4,8),true,(281487/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[110,
    17,
    108],⟨areaIndex (4,6,8),true,(295639/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[111,
    112,
    41],⟨areaIndex (4,7,8),true,(7029/25000)⟩⟩,
    .regular ⟨.polynomial 1,[186,
    47,
    15,
    148,
    174],⟨areaIndex (1,2,8),true,(27181/250000)⟩⟩,
    .regular ⟨.polynomial 2,[184,
    48,
    9,
    149,
    175],⟨areaIndex (1,7,8),true,(10717/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,7,8),true,(10717/100000)⟩,
    ⟨areaIndex (1,2,8),true,(27181/250000)⟩,
    ⟨areaIndex (4,7,8),true,(7029/25000)⟩,
    ⟨areaIndex (4,6,8),true,(295639/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(281487/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(151627/500000)⟩,
    ⟨areaIndex (1,5,7),true,(18837/62500)⟩,
    ⟨areaIndex (1,4,5),true,(318823/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 3,[186,
    3,
    158,
    141,
    111],⟨areaIndex (1,6,8),true,(149687/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[178,
    123,
    11,
    134,
    170],⟨areaIndex (2,7,8),true,(1527/15625)⟩⟩,
    .regular ⟨.polynomial 5,[19,
    116,
    156,
    7,
    163],⟨areaIndex (2,8,9),true,(99463/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    161,
    173,
    14,
    170],⟨areaIndex (0,4,6),true,(27233/250000)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    118,
    158,
    8,
    165],⟨areaIndex (3,8,9),true,(5977/62500)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    119,
    159,
    130,
    126],⟨areaIndex (0,4,9),true,(45779/250000)⟩⟩,
    .regular ⟨.polynomial 9,[16,
    120,
    160,
    8,
    167],⟨areaIndex (7,8,9),true,(23833/250000)⟩⟩,
    .regular ⟨.polynomial 10,[99,
    127,
    14,
    11,
    146],⟨areaIndex (3,4,5),true,(146899/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,5),true,(146899/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(23833/250000)⟩,
    ⟨areaIndex (0,4,9),true,(45779/250000)⟩,
    ⟨areaIndex (3,8,9),true,(5977/62500)⟩,
    ⟨areaIndex (0,4,6),true,(27233/250000)⟩,
    ⟨areaIndex (2,8,9),true,(99463/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(1527/15625)⟩,
    ⟨areaIndex (1,6,8),true,(149687/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 11,[100,
    130,
    153,
    12,
    136],⟨areaIndex (1,3,8),true,(27309/250000)⟩⟩,
    .regular ⟨.polynomial 12,[16,
    11,
    46,
    129,
    148],⟨areaIndex (4,5,7),true,(141393/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[46,
    124,
    15,
    135,
    136],⟨areaIndex (2,4,9),true,(111197/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [29,
    176] ⟨areaIndex (0,1,3),true,(66603/500000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    138] ⟨areaIndex (2,3,4),true,(36569/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[200,
    154,
    9,
    199,
    30,
    14,
    18],⟨areaIndex (2,6,8),true,(107191/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[201,
    155,
    10,
    200,
    30,
    34,
    3],⟨areaIndex (2,6,9),true,(164653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[202,
    156,
    11,
    201,
    29,
    6,
    19],⟨areaIndex (3,6,8),true,(10439/50000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,6,8),true,(10439/50000)⟩,
    ⟨areaIndex (2,6,9),true,(164653/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(107191/500000)⟩,
    ⟨areaIndex (2,3,4),true,(36569/200000)⟩,
    ⟨areaIndex (0,1,3),true,(66603/500000)⟩,
    ⟨areaIndex (2,4,9),true,(111197/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(141393/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(27309/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[203,
    157,
    12,
    202,
    29,
    40,
    141],⟨areaIndex (3,6,9),true,(15479/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[204,
    158,
    13,
    203,
    27,
    17,
    19],⟨areaIndex (6,7,8),true,(207151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[205,
    159,
    14,
    204,
    27,
    37,
    133],⟨areaIndex (6,7,9),true,(152113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[97,
    42,
    176,
    205,
    183,
    26,
    137],⟨areaIndex (4,5,6),true,(132859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[199,
    150,
    180,
    198,
    35,
    7,
    12],⟨areaIndex (3,4,6),true,(45949/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[200,
    151,
    181,
    199,
    33,
    153,
    11],⟨areaIndex (4,6,7),true,(131869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[183,
    136,
    176,
    16,
    10,
    114,
    13],⟨areaIndex (1,3,9),true,(124173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[149,
    137,
    18,
    148,
    169,
    164,
    22],⟨areaIndex (1,6,9),true,(52989/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,9),true,(52989/500000)⟩,
    ⟨areaIndex (1,3,9),true,(124173/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(131869/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(45949/250000)⟩,
    ⟨areaIndex (4,5,6),true,(132859/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(152113/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(207151/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(15479/100000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[150,
    138,
    19,
    149,
    11,
    29],⟨areaIndex (2,4,9),true,(1739/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[151,
    139,
    20,
    150,
    4,
    28],⟨areaIndex (4,6,9),true,(10977/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[102,
    138,
    140,
    0,
    64,
    52,
    27],⟨areaIndex (1,2,9),true,(11707/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[103,
    139,
    141,
    1,
    64,
    52,
    27],⟨areaIndex (1,7,9),true,(14509/125000)⟩⟩,
    .regular ⟨.polynomial 22,[214,
    185,
    4],⟨areaIndex (0,1,9),true,(145989/500000)⟩⟩,
    .regular ⟨.polynomial 23,[207,
    187,
    15],⟨areaIndex (0,2,8),true,(200191/500000)⟩⟩,
    .regular ⟨.polynomial 24,[208,
    187,
    15],⟨areaIndex (0,2,9),true,(350653/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[27,
    201,
    10],⟨areaIndex (0,3,4),true,(6027/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,4),true,(6027/15625)⟩,
    ⟨areaIndex (0,2,9),true,(350653/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(200191/500000)⟩,
    ⟨areaIndex (0,1,9),true,(145989/500000)⟩,
    ⟨areaIndex (1,7,9),true,(14509/125000)⟩,
    ⟨areaIndex (1,2,9),true,(11707/100000)⟩,
    ⟨areaIndex (4,6,9),true,(10977/100000)⟩,
    ⟨areaIndex (2,4,9),true,(1739/15625)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 26,[202,
    190,
    16],⟨areaIndex (0,3,8),true,(19739/50000)⟩⟩,
    .regular ⟨.polynomial 27,[203,
    190,
    16],⟨areaIndex (0,3,9),true,(34079/100000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    193,
    12],⟨areaIndex (0,4,7),true,(333801/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[189,
    29,
    149],⟨areaIndex (0,4,8),true,(92279/250000)⟩⟩,
    .regular ⟨.polynomial 30,[195,
    194,
    18],⟨areaIndex (0,7,8),true,(393151/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[196,
    194,
    18],⟨areaIndex (0,7,9),true,(338113/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[176,
    179,
    18],⟨areaIndex (1,4,5),true,(318859/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[36,
    14,
    153],⟨areaIndex (2,4,8),true,(303759/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,8),true,(303759/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(318859/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(338113/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(393151/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(92279/250000)⟩,
    ⟨areaIndex (0,4,7),true,(333801/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(34079/100000)⟩,
    ⟨areaIndex (0,3,8),true,(19739/50000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 36,[35,
    165,
    154],⟨areaIndex (3,4,8),true,(8801/31250)⟩⟩,
    .regular ⟨.polynomial 37,[155,
    15,
    153],⟨areaIndex (4,6,8),true,(29577/100000)⟩⟩,
    .regular ⟨.polynomial 38,[156,
    157,
    35],⟨areaIndex (4,7,8),true,(70333/250000)⟩⟩,
    .regular ⟨.polynomial 1,[231,
    41,
    13,
    193,
    219],⟨areaIndex (1,2,8),true,(108881/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[229,
    42,
    7,
    194,
    220],⟨areaIndex (1,7,8),true,(107301/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[231,
    3,
    203,
    186,
    156],⟨areaIndex (1,6,8),true,(149737/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[223,
    168,
    9,
    179,
    215],⟨areaIndex (2,7,8),true,(97813/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    161,
    201,
    7,
    208],⟨areaIndex (2,8,9),true,(24903/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,8,9),true,(24903/250000)⟩,
    ⟨areaIndex (2,7,8),true,(97813/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(149737/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(107301/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(108881/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(70333/250000)⟩,
    ⟨areaIndex (4,6,8),true,(29577/100000)⟩,
    ⟨areaIndex (3,4,8),true,(8801/31250)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 6,[16,
    206,
    218,
    12,
    215],⟨areaIndex (0,4,6),true,(27257/250000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    163,
    203,
    8,
    210],⟨areaIndex (3,8,9),true,(95689/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    164,
    204,
    175,
    171],⟨areaIndex (0,4,9),true,(183217/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[14,
    165,
    205,
    8,
    212],⟨areaIndex (7,8,9),true,(11927/125000)⟩⟩,
    .regular ⟨.polynomial 10,[144,
    172,
    13,
    11,
    191],⟨areaIndex (3,4,5),true,(4593/31250)⟩⟩,
    .regular ⟨.polynomial 11,[145,
    175,
    198,
    12,
    181],⟨areaIndex (1,3,8),true,(10927/100000)⟩⟩,
    .regular ⟨.polynomial 12,[15,
    11,
    91,
    174,
    193],⟨areaIndex (4,5,7),true,(70741/500000)⟩⟩,
    .regular ⟨.polynomial 13,[42,
    169,
    15,
    180,
    181],⟨areaIndex (2,4,9),true,(111411/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,9),true,(111411/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(70741/500000)⟩,
    ⟨areaIndex (1,3,8),true,(10927/100000)⟩,
    ⟨areaIndex (3,4,5),true,(4593/31250)⟩,
    ⟨areaIndex (7,8,9),true,(11927/125000)⟩,
    ⟨areaIndex (0,4,9),true,(183217/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(95689/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(27257/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    221] ⟨areaIndex (0,1,3),true,(4163/31250)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    183] ⟨areaIndex (2,3,4),true,(183149/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[245,
    199,
    9,
    244,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(214699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[246,
    200,
    10,
    245,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(20613/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[247,
    201,
    11,
    246,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(104443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[248,
    202,
    12,
    247,
    27,
    38,
    186],⟨areaIndex (3,6,9),true,(154861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[249,
    203,
    13,
    248,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(103677/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[250,
    204,
    14,
    249,
    25,
    35,
    178],⟨areaIndex (6,7,9),true,(38053/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (6,7,9),true,(38053/250000)⟩,
    ⟨areaIndex (6,7,8),true,(103677/500000)⟩,
    ⟨areaIndex (3,6,9),true,(154861/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(104443/500000)⟩,
    ⟨areaIndex (2,6,9),true,(20613/125000)⟩,
    ⟨areaIndex (2,6,8),true,(214699/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(183149/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(4163/31250)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[142,
    40,
    221,
    250,
    228,
    25,
    182],⟨areaIndex (4,5,6),true,(66433/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[244,
    195,
    225,
    243,
    33,
    7,
    12],⟨areaIndex (3,4,6),true,(91979/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[245,
    196,
    226,
    244,
    31,
    198,
    11],⟨areaIndex (4,6,7),true,(65957/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[228,
    181,
    221,
    16,
    10,
    159,
    13],⟨areaIndex (1,3,9),true,(124199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[194,
    182,
    18,
    193,
    214,
    209,
    22],⟨areaIndex (1,6,9),true,(10599/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[195,
    183,
    19,
    194,
    11,
    29],⟨areaIndex (2,4,9),true,(111481/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[196,
    184,
    20,
    195,
    4,
    28],⟨areaIndex (4,6,9),true,(109837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[147,
    183,
    185,
    0,
    109,
    97,
    27],⟨areaIndex (1,2,9),true,(11717/100000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,2,9),true,(11717/100000)⟩,
    ⟨areaIndex (4,6,9),true,(109837/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111481/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(10599/100000)⟩,
    ⟨areaIndex (1,3,9),true,(124199/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(65957/500000)⟩,
    ⟨areaIndex (3,4,6),true,(91979/500000)⟩,
    ⟨areaIndex (4,5,6),true,(66433/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[148,
    184,
    186,
    1,
    109,
    97,
    27],⟨areaIndex (1,7,9),true,(116157/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[259,
    230,
    4],⟨areaIndex (0,1,9),true,(29199/100000)⟩⟩,
    .regular ⟨.polynomial 23,[252,
    232,
    15],⟨areaIndex (0,2,8),true,(400699/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[253,
    232,
    15],⟨areaIndex (0,2,9),true,(43863/125000)⟩⟩,
    .regular ⟨.polynomial 25,[27,
    246,
    10],⟨areaIndex (0,3,4),true,(192993/500000)⟩⟩,
    .regular ⟨.polynomial 26,[247,
    235,
    16],⟨areaIndex (0,3,8),true,(197443/500000)⟩⟩,
    .regular ⟨.polynomial 27,[248,
    235,
    16],⟨areaIndex (0,3,9),true,(340861/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    238,
    12],⟨areaIndex (0,4,7),true,(166971/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,7),true,(166971/500000)⟩,
    ⟨areaIndex (0,3,9),true,(340861/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(197443/500000)⟩,
    ⟨areaIndex (0,3,4),true,(192993/500000)⟩,
    ⟨areaIndex (0,2,9),true,(43863/125000)⟩,
    ⟨areaIndex (0,2,8),true,(400699/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(29199/100000)⟩,
    ⟨areaIndex (1,7,9),true,(116157/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 29,[234,
    29,
    194],⟨areaIndex (0,4,8),true,(369217/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[240,
    239,
    18],⟨areaIndex (0,7,8),true,(196677/500000)⟩⟩,
    .regular ⟨.polynomial 31,[241,
    239,
    18],⟨areaIndex (0,7,9),true,(84553/250000)⟩⟩,
    .regular ⟨.polynomial 33,[221,
    224,
    18],⟨areaIndex (1,4,5),true,(159433/500000)⟩⟩,
    .regular ⟨.polynomial 35,[36,
    14,
    198],⟨areaIndex (2,4,8),true,(304093/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[35,
    210,
    199],⟨areaIndex (3,4,8),true,(281689/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[200,
    15,
    198],⟨areaIndex (4,6,8),true,(295837/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[201,
    202,
    35],⟨areaIndex (4,7,8),true,(35177/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,7,8),true,(35177/125000)⟩,
    ⟨areaIndex (4,6,8),true,(295837/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(281689/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(304093/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(159433/500000)⟩,
    ⟨areaIndex (0,7,9),true,(84553/250000)⟩,
    ⟨areaIndex (0,7,8),true,(196677/500000)⟩,
    ⟨areaIndex (0,4,8),true,(369217/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 1,[276,
    41,
    13,
    238,
    264],⟨areaIndex (1,2,8),true,(108969/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[274,
    42,
    7,
    239,
    265],⟨areaIndex (1,7,8),true,(26841/250000)⟩⟩,
    .regular ⟨.polynomial 3,[276,
    3,
    248,
    231,
    201],⟨areaIndex (1,6,8),true,(149763/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[268,
    213,
    9,
    224,
    260],⟨areaIndex (2,7,8),true,(48927/500000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    206,
    246,
    7,
    253],⟨areaIndex (2,8,9),true,(12463/125000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    251,
    263,
    12,
    260],⟨areaIndex (0,4,6),true,(109079/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    208,
    248,
    8,
    255],⟨areaIndex (3,8,9),true,(2991/31250)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    209,
    249,
    220,
    216],⟨areaIndex (0,4,9),true,(183247/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,9),true,(183247/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(2991/31250)⟩,
    ⟨areaIndex (0,4,6),true,(109079/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(12463/125000)⟩,
    ⟨areaIndex (2,7,8),true,(48927/500000)⟩,
    ⟨areaIndex (1,6,8),true,(149763/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(26841/250000)⟩,
    ⟨areaIndex (1,2,8),true,(108969/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 9,[14,
    210,
    250,
    8,
    257],⟨areaIndex (7,8,9),true,(95457/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[189,
    217,
    13,
    11,
    236],⟨areaIndex (3,4,5),true,(36751/250000)⟩⟩,
    .regular ⟨.polynomial 11,[190,
    220,
    243,
    12,
    226],⟨areaIndex (1,3,8),true,(109283/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[15,
    11,
    136,
    219,
    238],⟨areaIndex (4,5,7),true,(141521/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[42,
    214,
    15,
    225,
    226],⟨areaIndex (2,4,9),true,(111557/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    266] ⟨areaIndex (0,1,3),true,(133221/1000000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    228] ⟨areaIndex (2,3,4),true,(183351/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[290,
    244,
    9,
    289,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(214891/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,6,8),true,(214891/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(183351/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(133221/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111557/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(141521/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(109283/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(36751/250000)⟩,
    ⟨areaIndex (7,8,9),true,(95457/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[291,
    245,
    10,
    290,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(82531/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[292,
    246,
    11,
    291,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(208929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[293,
    247,
    12,
    292,
    27,
    38,
    231],⟨areaIndex (3,6,9),true,(154887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[294,
    248,
    13,
    293,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(51863/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[295,
    249,
    14,
    294,
    25,
    35,
    223],⟨areaIndex (6,7,9),true,(76129/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[187,
    40,
    266,
    295,
    273,
    25,
    227],⟨areaIndex (4,5,6),true,(132867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[289,
    240,
    270,
    288,
    33,
    7,
    12],⟨areaIndex (3,4,6),true,(184041/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[290,
    241,
    271,
    289,
    31,
    243,
    11],⟨areaIndex (4,6,7),true,(65969/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,6,7),true,(65969/500000)⟩,
    ⟨areaIndex (3,4,6),true,(184041/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(132867/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(76129/500000)⟩,
    ⟨areaIndex (6,7,8),true,(51863/250000)⟩,
    ⟨areaIndex (3,6,9),true,(154887/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(208929/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(82531/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[273,
    226,
    266,
    16,
    10,
    204,
    13],⟨areaIndex (1,3,9),true,(124209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[239,
    227,
    18,
    238,
    259,
    254,
    22],⟨areaIndex (1,6,9),true,(26499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[240,
    228,
    19,
    239,
    11,
    29],⟨areaIndex (2,4,9),true,(27901/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[241,
    229,
    20,
    240,
    4,
    28],⟨areaIndex (4,6,9),true,(109871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[192,
    228,
    230,
    0,
    154,
    142,
    27],⟨areaIndex (1,2,9),true,(117227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[193,
    229,
    231,
    1,
    154,
    142,
    27],⟨areaIndex (1,7,9),true,(116197/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[304,
    275,
    4],⟨areaIndex (0,1,9),true,(72999/250000)⟩⟩,
    .regular ⟨.polynomial 23,[297,
    277,
    15],⟨areaIndex (0,2,8),true,(400891/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,8),true,(400891/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(72999/250000)⟩,
    ⟨areaIndex (1,7,9),true,(116197/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(117227/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109871/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(27901/250000)⟩,
    ⟨areaIndex (1,6,9),true,(26499/250000)⟩,
    ⟨areaIndex (1,3,9),true,(124209/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 24,[298,
    277,
    15],⟨areaIndex (0,2,9),true,(175531/500000)⟩⟩,
    .regular ⟨.polynomial 25,[27,
    291,
    10],⟨areaIndex (0,3,4),true,(9653/25000)⟩⟩,
    .regular ⟨.polynomial 26,[292,
    280,
    16],⟨areaIndex (0,3,8),true,(394929/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[293,
    280,
    16],⟨areaIndex (0,3,9),true,(340887/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    283,
    12],⟨areaIndex (0,4,7),true,(334017/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[279,
    29,
    239],⟨areaIndex (0,4,8),true,(369247/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[285,
    284,
    18],⟨areaIndex (0,7,8),true,(98363/250000)⟩⟩,
    .regular ⟨.polynomial 31,[286,
    284,
    18],⟨areaIndex (0,7,9),true,(169129/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,7,9),true,(169129/500000)⟩,
    ⟨areaIndex (0,7,8),true,(98363/250000)⟩,
    ⟨areaIndex (0,4,8),true,(369247/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(334017/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(340887/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(394929/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(9653/25000)⟩,
    ⟨areaIndex (0,2,9),true,(175531/500000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 33,[266,
    269,
    18],⟨areaIndex (1,4,5),true,(318867/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[36,
    14,
    243],⟨areaIndex (2,4,8),true,(76077/250000)⟩⟩,
    .regular ⟨.polynomial 36,[35,
    255,
    244],⟨areaIndex (3,4,8),true,(17607/62500)⟩⟩,
    .regular ⟨.polynomial 37,[245,
    15,
    243],⟨areaIndex (4,6,8),true,(295871/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[246,
    247,
    35],⟨areaIndex (4,7,8),true,(281457/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[321,
    41,
    13,
    283,
    309],⟨areaIndex (1,2,8),true,(5451/50000)⟩⟩,
    .regular ⟨.polynomial 2,[319,
    42,
    7,
    284,
    310],⟨areaIndex (1,7,8),true,(53697/500000)⟩⟩,
    .regular ⟨.polynomial 3,[321,
    3,
    293,
    276,
    246],⟨areaIndex (1,6,8),true,(9361/62500)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,6,8),true,(9361/62500)⟩,
    ⟨areaIndex (1,7,8),true,(53697/500000)⟩,
    ⟨areaIndex (1,2,8),true,(5451/50000)⟩,
    ⟨areaIndex (4,7,8),true,(281457/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(295871/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(17607/62500)⟩,
    ⟨areaIndex (2,4,8),true,(76077/250000)⟩,
    ⟨areaIndex (1,4,5),true,(318867/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 4,[313,
    258,
    9,
    269,
    305],⟨areaIndex (2,7,8),true,(48937/500000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    251,
    291,
    7,
    298],⟨areaIndex (2,8,9),true,(99761/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    296,
    308,
    12,
    305],⟨areaIndex (0,4,6),true,(109103/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    253,
    293,
    8,
    300],⟨areaIndex (3,8,9),true,(95721/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    254,
    294,
    265,
    261],⟨areaIndex (0,4,9),true,(91629/500000)⟩⟩,
    .regular ⟨.polynomial 9,[14,
    255,
    295,
    8,
    302],⟨areaIndex (7,8,9),true,(23869/250000)⟩⟩,
    .regular ⟨.polynomial 10,[234,
    262,
    13,
    11,
    281],⟨areaIndex (3,4,5),true,(73507/500000)⟩⟩,
    .regular ⟨.polynomial 11,[235,
    265,
    288,
    12,
    271],⟨areaIndex (1,3,8),true,(13661/125000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,8),true,(13661/125000)⟩,
    ⟨areaIndex (3,4,5),true,(73507/500000)⟩,
    ⟨areaIndex (7,8,9),true,(23869/250000)⟩,
    ⟨areaIndex (0,4,9),true,(91629/500000)⟩,
    ⟨areaIndex (3,8,9),true,(95721/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(109103/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(99761/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(48937/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 12,[15,
    11,
    181,
    264,
    283],⟨areaIndex (4,5,7),true,(141539/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[42,
    259,
    15,
    270,
    271],⟨areaIndex (2,4,9),true,(111653/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [27,
    311] ⟨areaIndex (0,1,3),true,(16653/125000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    273] ⟨areaIndex (2,3,4),true,(4587/25000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[335,
    289,
    9,
    334,
    28,
    14,
    18],⟨areaIndex (2,6,8),true,(6719/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[336,
    290,
    10,
    335,
    28,
    32,
    3],⟨areaIndex (2,6,9),true,(82581/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[337,
    291,
    11,
    336,
    27,
    6,
    19],⟨areaIndex (3,6,8),true,(104473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[338,
    292,
    12,
    337,
    27,
    38,
    276],⟨areaIndex (3,6,9),true,(154897/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,6,9),true,(154897/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(104473/500000)⟩,
    ⟨areaIndex (2,6,9),true,(82581/500000)⟩,
    ⟨areaIndex (2,6,8),true,(6719/31250)⟩,
    ⟨areaIndex (2,3,4),true,(4587/25000)⟩,
    ⟨areaIndex (0,1,3),true,(16653/125000)⟩,
    ⟨areaIndex (2,4,9),true,(111653/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(141539/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[339,
    293,
    13,
    338,
    25,
    17,
    19],⟨areaIndex (6,7,8),true,(207499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[340,
    294,
    14,
    339,
    25,
    35,
    268],⟨areaIndex (6,7,9),true,(3807/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[333,
    284,
    314,
    332,
    32,
    6,
    11],⟨areaIndex (3,4,6),true,(46021/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[334,
    285,
    315,
    333,
    30,
    287,
    10],⟨areaIndex (4,6,7),true,(131951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[317,
    270,
    310,
    15,
    9,
    248,
    12],⟨areaIndex (1,3,9),true,(124213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[283,
    271,
    17,
    282,
    304,
    28,
    253],⟨areaIndex (1,5,9),true,(33109/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[284,
    272,
    18,
    283,
    304,
    299,
    22],⟨areaIndex (1,6,9),true,(105999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[285,
    273,
    19,
    284,
    11,
    29],⟨areaIndex (2,4,9),true,(55841/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,9),true,(55841/500000)⟩,
    ⟨areaIndex (1,6,9),true,(105999/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(33109/100000)⟩,
    ⟨areaIndex (1,3,9),true,(124213/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(131951/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(46021/250000)⟩,
    ⟨areaIndex (6,7,9),true,(3807/25000)⟩,
    ⟨areaIndex (6,7,8),true,(207499/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[286,
    274,
    20,
    285,
    5,
    28],⟨areaIndex (4,6,9),true,(109889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[237,
    273,
    275,
    0,
    199,
    187,
    27],⟨areaIndex (1,2,9),true,(5863/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[238,
    274,
    276,
    1,
    199,
    187,
    27],⟨areaIndex (1,7,9),true,(14527/125000)⟩⟩,
    .regular ⟨.polynomial 22,[349,
    320,
    4],⟨areaIndex (0,1,9),true,(291999/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[342,
    322,
    15],⟨areaIndex (0,2,8),true,(25063/62500)⟩⟩,
    .regular ⟨.polynomial 24,[343,
    322,
    15],⟨areaIndex (0,2,9),true,(175581/500000)⟩⟩,
    .regular ⟨.polynomial 25,[27,
    336,
    11],⟨areaIndex (0,3,4),true,(386187/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[337,
    325,
    16],⟨areaIndex (0,3,8),true,(197473/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,8),true,(197473/500000)⟩,
    ⟨areaIndex (0,3,4),true,(386187/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(175581/500000)⟩,
    ⟨areaIndex (0,2,8),true,(25063/62500)⟩,
    ⟨areaIndex (0,1,9),true,(291999/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(14527/125000)⟩,
    ⟨areaIndex (1,2,9),true,(5863/50000)⟩,
    ⟨areaIndex (4,6,9),true,(109889/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 27,[338,
    325,
    16],⟨areaIndex (0,3,9),true,(340897/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    328,
    13],⟨areaIndex (0,4,7),true,(167027/500000)⟩⟩,
    .regular ⟨.polynomial 29,[324,
    29,
    284],⟨areaIndex (0,4,8),true,(184629/500000)⟩⟩,
    .regular ⟨.polynomial 30,[330,
    329,
    18],⟨areaIndex (0,7,8),true,(393499/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[331,
    329,
    18],⟨areaIndex (0,7,9),true,(8457/25000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    13,
    287],⟨areaIndex (2,4,8),true,(304443/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    299,
    288],⟨areaIndex (3,4,8),true,(281721/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[289,
    14,
    287],⟨areaIndex (4,6,8),true,(295889/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,6,8),true,(295889/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(281721/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(304443/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(8457/25000)⟩,
    ⟨areaIndex (0,7,8),true,(393499/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(184629/500000)⟩,
    ⟨areaIndex (0,4,7),true,(167027/500000)⟩,
    ⟨areaIndex (0,3,9),true,(340897/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 38,[290,
    291,
    34],⟨areaIndex (4,7,8),true,(70369/250000)⟩⟩,
    .regular ⟨.polynomial 1,[365,
    40,
    12,
    327,
    353],⟨areaIndex (1,2,8),true,(2181/20000)⟩⟩,
    .regular ⟨.polynomial 2,[363,
    41,
    6,
    328,
    354],⟨areaIndex (1,7,8),true,(107409/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[365,
    3,
    337,
    320,
    290],⟨areaIndex (1,6,8),true,(149783/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[357,
    302,
    8,
    313,
    349],⟨areaIndex (2,7,8),true,(97883/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    295,
    335,
    7,
    342],⟨areaIndex (2,8,9),true,(99797/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    340,
    352,
    11,
    349],⟨areaIndex (0,4,6),true,(54557/500000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    297,
    337,
    8,
    344],⟨areaIndex (3,8,9),true,(3829/40000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,8,9),true,(3829/40000)⟩,
    ⟨areaIndex (0,4,6),true,(54557/500000)⟩,
    ⟨areaIndex (2,8,9),true,(99797/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97883/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(149783/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(107409/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(2181/20000)⟩,
    ⟨areaIndex (4,7,8),true,(70369/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 8,[15,
    298,
    338,
    309,
    305],⟨areaIndex (0,4,9),true,(91631/500000)⟩⟩,
    .regular ⟨.polynomial 9,[13,
    299,
    339,
    8,
    346],⟨areaIndex (7,8,9),true,(47743/500000)⟩⟩,
    .regular ⟨.polynomial 10,[278,
    306,
    57,
    11,
    325],⟨areaIndex (3,4,5),true,(73509/500000)⟩⟩,
    .regular ⟨.polynomial 11,[279,
    309,
    332,
    12,
    315],⟨areaIndex (1,3,8),true,(10929/100000)⟩⟩,
    .regular ⟨.polynomial 12,[59,
    11,
    225,
    308,
    327],⟨areaIndex (4,5,7),true,(141547/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[41,
    303,
    15,
    314,
    315],⟨areaIndex (2,4,9),true,(111713/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [26,
    355] ⟨areaIndex (0,1,3),true,(5329/40000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    317] ⟨areaIndex (2,3,4),true,(91781/500000)⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,4),true,(91781/500000)⟩,
    ⟨areaIndex (0,1,3),true,(5329/40000)⟩,
    ⟨areaIndex (2,4,9),true,(111713/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(141547/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(10929/100000)⟩,
    ⟨areaIndex (3,4,5),true,(73509/500000)⟩,
    ⟨areaIndex (7,8,9),true,(47743/500000)⟩,
    ⟨areaIndex (0,4,9),true,(91631/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[379,
    333,
    9,
    378,
    27,
    14,
    18],⟨areaIndex (2,6,8),true,(5377/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[380,
    334,
    10,
    379,
    27,
    31,
    3],⟨areaIndex (2,6,9),true,(20653/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[381,
    335,
    11,
    380,
    26,
    6,
    19],⟨areaIndex (3,6,8),true,(208953/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[382,
    336,
    12,
    381,
    26,
    38,
    320],⟨areaIndex (3,6,9),true,(154901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[383,
    337,
    13,
    382,
    24,
    17,
    19],⟨areaIndex (6,7,8),true,(103761/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[384,
    338,
    14,
    383,
    24,
    34,
    312],⟨areaIndex (6,7,9),true,(15229/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[377,
    328,
    358,
    376,
    31,
    6,
    11],⟨areaIndex (3,4,6),true,(92053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[378,
    329,
    359,
    377,
    29,
    331,
    10],⟨areaIndex (4,6,7),true,(131957/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,7),true,(131957/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(92053/500000)⟩,
    ⟨areaIndex (6,7,9),true,(15229/100000)⟩,
    ⟨areaIndex (6,7,8),true,(103761/500000)⟩,
    ⟨areaIndex (3,6,9),true,(154901/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(208953/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(20653/125000)⟩,
    ⟨areaIndex (2,6,8),true,(5377/25000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[361,
    314,
    354,
    15,
    9,
    292,
    12],⟨areaIndex (1,3,9),true,(62107/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[327,
    315,
    17,
    326,
    347,
    342,
    21],⟨areaIndex (1,6,9),true,(53/500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[328,
    316,
    18,
    327,
    10,
    28],⟨areaIndex (2,4,9),true,(27933/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[329,
    317,
    19,
    328,
    4,
    27],⟨areaIndex (4,6,9),true,(54949/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[280,
    316,
    318,
    0,
    242,
    230,
    26],⟨areaIndex (1,2,9),true,(117279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[281,
    317,
    319,
    1,
    242,
    230,
    26],⟨areaIndex (1,7,9),true,(58113/500000)⟩⟩,
    .regular ⟨.polynomial 22,[392,
    363,
    4],⟨areaIndex (0,1,9),true,(73/250)⟩⟩,
    .regular ⟨.polynomial 23,[385,
    365,
    14],⟨areaIndex (0,2,8),true,(10027/25000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,8),true,(10027/25000)⟩,
    ⟨areaIndex (0,1,9),true,(73/250)⟩,
    ⟨areaIndex (1,7,9),true,(58113/500000)⟩,
    ⟨areaIndex (1,2,9),true,(117279/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54949/500000)⟩,
    ⟨areaIndex (2,4,9),true,(27933/250000)⟩,
    ⟨areaIndex (1,6,9),true,(53/500)⟩,
    ⟨areaIndex (1,3,9),true,(62107/500000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 24,[386,
    365,
    14],⟨areaIndex (0,2,9),true,(43903/125000)⟩⟩,
    .regular ⟨.polynomial 25,[26,
    379,
    10],⟨areaIndex (0,3,4),true,(19311/50000)⟩⟩,
    .regular ⟨.polynomial 26,[380,
    368,
    15],⟨areaIndex (0,3,8),true,(394953/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[381,
    368,
    15],⟨areaIndex (0,3,9),true,(340901/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[29,
    371,
    12],⟨areaIndex (0,4,7),true,(334071/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[367,
    28,
    327],⟨areaIndex (0,4,8),true,(184631/500000)⟩⟩,
    .regular ⟨.polynomial 30,[373,
    372,
    17],⟨areaIndex (0,7,8),true,(196761/500000)⟩⟩,
    .regular ⟨.polynomial 31,[374,
    372,
    17],⟨areaIndex (0,7,9),true,(33829/100000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,7,9),true,(33829/100000)⟩,
    ⟨areaIndex (0,7,8),true,(196761/500000)⟩,
    ⟨areaIndex (0,4,8),true,(184631/500000)⟩,
    ⟨areaIndex (0,4,7),true,(334071/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(340901/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(394953/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(19311/50000)⟩,
    ⟨areaIndex (0,2,9),true,(43903/125000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 35,[34,
    13,
    330],⟨areaIndex (2,4,8),true,(304529/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[33,
    342,
    331],⟨areaIndex (3,4,8),true,(11269/40000)⟩⟩,
    .regular ⟨.polynomial 37,[332,
    14,
    330],⟨areaIndex (4,6,8),true,(147949/500000)⟩⟩,
    .regular ⟨.polynomial 38,[333,
    334,
    33],⟨areaIndex (4,7,8),true,(140743/500000)⟩⟩,
    .regular ⟨.polynomial 1,[408,
    39,
    12,
    370,
    396],⟨areaIndex (1,2,8),true,(27267/250000)⟩⟩,
    .regular ⟨.polynomial 2,[406,
    40,
    6,
    371,
    397],⟨areaIndex (1,7,8),true,(13427/125000)⟩⟩,
    .regular ⟨.polynomial 4,[399,
    344,
    7,
    355,
    391],⟨areaIndex (2,7,8),true,(3059/31250)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    337,
    377,
    6,
    384],⟨areaIndex (2,8,9),true,(99819/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,8,9),true,(99819/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(3059/31250)⟩,
    ⟨areaIndex (1,7,8),true,(13427/125000)⟩,
    ⟨areaIndex (1,2,8),true,(27267/250000)⟩,
    ⟨areaIndex (4,7,8),true,(140743/500000)⟩,
    ⟨areaIndex (4,6,8),true,(147949/500000)⟩,
    ⟨areaIndex (3,4,8),true,(11269/40000)⟩,
    ⟨areaIndex (2,4,8),true,(304529/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 6,[14,
    382,
    394,
    10,
    391],⟨areaIndex (0,4,6),true,(341/3125)⟩⟩,
    .regular ⟨.polynomial 7,[14,
    339,
    379,
    7,
    386],⟨areaIndex (3,8,9),true,(95727/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[14,
    340,
    380,
    351,
    347],⟨areaIndex (0,4,9),true,(5727/31250)⟩⟩,
    .regular ⟨.polynomial 9,[12,
    341,
    381,
    7,
    388],⟨areaIndex (7,8,9),true,(9549/100000)⟩⟩,
    .regular ⟨.polynomial 10,[320,
    348,
    99,
    10,
    367],⟨areaIndex (3,4,5),true,(7351/50000)⟩⟩,
    .regular ⟨.polynomial 11,[321,
    351,
    374,
    11,
    357],⟨areaIndex (1,3,8),true,(109291/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[101,
    10,
    267,
    350,
    369],⟨areaIndex (4,5,7),true,(8847/62500)⟩⟩,
    .regular ⟨.polynomial 13,[39,
    345,
    14,
    356,
    357],⟨areaIndex (2,4,9),true,(13969/125000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,4,9),true,(13969/125000)⟩,
    ⟨areaIndex (4,5,7),true,(8847/62500)⟩,
    ⟨areaIndex (1,3,8),true,(109291/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(7351/50000)⟩,
    ⟨areaIndex (7,8,9),true,(9549/100000)⟩,
    ⟨areaIndex (0,4,9),true,(5727/31250)⟩,
    ⟨areaIndex (3,8,9),true,(95727/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(341/3125)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.support 17 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    397] ⟨areaIndex (0,1,3),true,(66613/500000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [16,
    359] ⟨areaIndex (2,3,4),true,(183613/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[421,
    375,
    9,
    420,
    26,
    13,
    17],⟨areaIndex (2,6,8),true,(53781/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[422,
    376,
    10,
    421,
    26,
    30,
    3],⟨areaIndex (2,6,9),true,(165263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[423,
    377,
    11,
    422,
    25,
    6,
    18],⟨areaIndex (3,6,8),true,(52239/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[424,
    378,
    12,
    423,
    25,
    36,
    362],⟨areaIndex (3,6,9),true,(77451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[425,
    379,
    13,
    424,
    23,
    16,
    18],⟨areaIndex (6,7,8),true,(207533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[426,
    380,
    14,
    425,
    23,
    33,
    354],⟨areaIndex (6,7,9),true,(30459/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (6,7,9),true,(30459/200000)⟩,
    ⟨areaIndex (6,7,8),true,(207533/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(77451/500000)⟩,
    ⟨areaIndex (3,6,8),true,(52239/250000)⟩,
    ⟨areaIndex (2,6,9),true,(165263/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(53781/250000)⟩,
    ⟨areaIndex (2,3,4),true,(183613/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(66613/500000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[419,
    370,
    400,
    418,
    30,
    6,
    11],⟨areaIndex (3,4,6),true,(184119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[420,
    371,
    401,
    419,
    28,
    373,
    10],⟨areaIndex (4,6,7),true,(3299/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[403,
    356,
    396,
    15,
    9,
    334,
    12],⟨areaIndex (1,3,9),true,(24843/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[369,
    357,
    17,
    368,
    9,
    26],⟨areaIndex (2,4,9),true,(111763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[370,
    358,
    18,
    369,
    3,
    25],⟨areaIndex (4,6,9),true,(109903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[371,
    359,
    19,
    370,
    369,
    135,
    340],⟨areaIndex (5,6,9),true,(119539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[322,
    358,
    360,
    1,
    284,
    272,
    25],⟨areaIndex (1,2,9),true,(11729/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[323,
    359,
    361,
    2,
    284,
    272,
    25],⟨areaIndex (1,7,9),true,(11623/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (1,7,9),true,(11623/100000)⟩,
    ⟨areaIndex (1,2,9),true,(11729/100000)⟩,
    ⟨areaIndex (5,6,9),true,(119539/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109903/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111763/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(24843/200000)⟩,
    ⟨areaIndex (4,6,7),true,(3299/25000)⟩,
    ⟨areaIndex (3,4,6),true,(184119/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 23,[426,
    406,
    13],⟨areaIndex (0,2,8),true,(100281/250000)⟩⟩,
    .regular ⟨.polynomial 24,[427,
    406,
    13],⟨areaIndex (0,2,9),true,(351263/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[25,
    420,
    9],⟨areaIndex (0,3,4),true,(386239/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[421,
    409,
    14],⟨areaIndex (0,3,8),true,(98739/250000)⟩⟩,
    .regular ⟨.polynomial 27,[422,
    409,
    14],⟨areaIndex (0,3,9),true,(170451/500000)⟩⟩,
    .regular ⟨.polynomial 28,[28,
    412,
    11],⟨areaIndex (0,4,7),true,(1044/3125)⟩⟩,
    .regular ⟨.polynomial 29,[408,
    27,
    368],⟨areaIndex (0,4,8),true,(23079/62500)⟩⟩,
    .regular ⟨.polynomial 30,[414,
    413,
    16],⟨areaIndex (0,7,8),true,(393533/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,7,8),true,(393533/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(23079/62500)⟩,
    ⟨areaIndex (0,4,7),true,(1044/3125)⟩,
    ⟨areaIndex (0,3,9),true,(170451/500000)⟩,
    ⟨areaIndex (0,3,8),true,(98739/250000)⟩,
    ⟨areaIndex (0,3,4),true,(386239/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(351263/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(100281/250000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 31,[415,
    413,
    16],⟨areaIndex (0,7,9),true,(67659/200000)⟩⟩,
    .regular ⟨.polynomial 35,[33,
    13,
    371],⟨areaIndex (2,4,8),true,(152291/500000)⟩⟩,
    .regular ⟨.polynomial 36,[32,
    383,
    372],⟨areaIndex (3,4,8),true,(281727/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[373,
    14,
    371],⟨areaIndex (4,6,8),true,(295903/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[374,
    375,
    32],⟨areaIndex (4,7,8),true,(28149/100000)⟩⟩,
    .regular ⟨.polynomial 1,[449,
    38,
    12,
    411,
    437],⟨areaIndex (1,2,8),true,(109079/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[447,
    39,
    6,
    412,
    438],⟨areaIndex (1,7,8),true,(107419/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[449,
    3,
    421,
    404,
    374],⟨areaIndex (1,6,8),true,(37447/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,6,8),true,(37447/250000)⟩,
    ⟨areaIndex (1,7,8),true,(107419/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(109079/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(28149/100000)⟩,
    ⟨areaIndex (4,6,8),true,(295903/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(281727/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(152291/500000)⟩,
    ⟨areaIndex (0,7,9),true,(67659/200000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 4,[441,
    386,
    8,
    397,
    433],⟨areaIndex (2,7,8),true,(9789/100000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    379,
    419,
    7,
    426],⟨areaIndex (2,8,9),true,(99833/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    424,
    436,
    11,
    433],⟨areaIndex (0,4,6),true,(109123/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[11,
    381,
    421,
    6,
    428],⟨areaIndex (7,8,9),true,(95493/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[360,
    388,
    139,
    9,
    407],⟨areaIndex (3,4,5),true,(147021/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[361,
    391,
    414,
    10,
    397],⟨areaIndex (1,3,8),true,(27323/250000)⟩⟩,
    .regular ⟨.polynomial 12,[141,
    9,
    307,
    390,
    409],⟨areaIndex (4,5,7),true,(70777/500000)⟩⟩,
    .regular ⟨.polynomial 13,[37,
    385,
    13,
    396,
    397],⟨areaIndex (2,4,9),true,(3493/31250)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,4,9),true,(3493/31250)⟩,
    ⟨areaIndex (4,5,7),true,(70777/500000)⟩,
    ⟨areaIndex (1,3,8),true,(27323/250000)⟩,
    ⟨areaIndex (3,4,5),true,(147021/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(95493/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(109123/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(99833/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(9789/100000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    398] ⟨areaIndex (2,3,4),true,(36729/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[460,
    414,
    6,
    459,
    24,
    11,
    15],⟨areaIndex (2,6,8),true,(13447/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[461,
    415,
    7,
    460,
    24,
    27,
    2],⟨areaIndex (2,6,9),true,(165287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[462,
    416,
    8,
    461,
    23,
    5,
    16],⟨areaIndex (3,6,8),true,(104479/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[463,
    417,
    9,
    462,
    23,
    33,
    401],⟨areaIndex (3,6,9),true,(154903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[464,
    418,
    10,
    463,
    21,
    14,
    16],⟨areaIndex (6,7,8),true,(103769/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[465,
    419,
    11,
    464,
    21,
    30,
    393],⟨areaIndex (6,7,9),true,(152297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[458,
    409,
    439,
    457,
    28,
    6,
    10],⟨areaIndex (3,4,6),true,(184127/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,6),true,(184127/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(152297/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(103769/500000)⟩,
    ⟨areaIndex (3,6,9),true,(154903/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(104479/500000)⟩,
    ⟨areaIndex (2,6,9),true,(165287/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(13447/62500)⟩,
    ⟨areaIndex (2,3,4),true,(36729/200000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[459,
    410,
    440,
    458,
    26,
    412,
    9],⟨areaIndex (4,6,7),true,(131961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[442,
    395,
    435,
    54,
    48,
    373,
    11],⟨areaIndex (1,3,9),true,(15527/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[408,
    396,
    56,
    407,
    428,
    423,
    18],⟨areaIndex (1,6,9),true,(53001/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[409,
    397,
    57,
    408,
    10,
    25],⟨areaIndex (2,4,9),true,(111783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[410,
    398,
    58,
    409,
    4,
    24],⟨areaIndex (4,6,9),true,(54953/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[361,
    397,
    399,
    0,
    323,
    311,
    23],⟨areaIndex (1,2,9),true,(58649/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[362,
    398,
    400,
    1,
    323,
    311,
    23],⟨areaIndex (1,7,9),true,(14529/125000)⟩⟩,
    .regular ⟨.polynomial 22,[473,
    444,
    4],⟨areaIndex (0,1,9),true,(146001/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,1,9),true,(146001/500000)⟩,
    ⟨areaIndex (1,7,9),true,(14529/125000)⟩,
    ⟨areaIndex (1,2,9),true,(58649/500000)⟩,
    ⟨areaIndex (4,6,9),true,(54953/500000)⟩,
    ⟨areaIndex (2,4,9),true,(111783/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(53001/500000)⟩,
    ⟨areaIndex (1,3,9),true,(15527/125000)⟩,
    ⟨areaIndex (4,6,7),true,(131961/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 23,[466,
    446,
    14],⟨areaIndex (0,2,8),true,(6268/15625)⟩⟩,
    .regular ⟨.polynomial 24,[467,
    446,
    14],⟨areaIndex (0,2,9),true,(351287/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[23,
    460,
    10],⟨areaIndex (0,3,4),true,(309/800)⟩⟩,
    .regular ⟨.polynomial 26,[461,
    449,
    15],⟨areaIndex (0,3,8),true,(197479/500000)⟩⟩,
    .regular ⟨.polynomial 27,[462,
    449,
    15],⟨areaIndex (0,3,9),true,(340903/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[26,
    452,
    12],⟨areaIndex (0,4,7),true,(83521/250000)⟩⟩,
    .regular ⟨.polynomial 30,[453,
    452,
    16],⟨areaIndex (0,7,8),true,(196769/500000)⟩⟩,
    .regular ⟨.polynomial 31,[454,
    452,
    16],⟨areaIndex (0,7,9),true,(338297/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,7,9),true,(338297/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(196769/500000)⟩,
    ⟨areaIndex (0,4,7),true,(83521/250000)⟩,
    ⟨areaIndex (0,3,9),true,(340903/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(197479/500000)⟩,
    ⟨areaIndex (0,3,4),true,(309/800)⟩,
    ⟨areaIndex (0,2,9),true,(351287/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(6268/15625)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 35,[30,
    12,
    410],⟨areaIndex (2,4,8),true,(38077/125000)⟩⟩,
    .regular ⟨.polynomial 37,[411,
    12,
    409],⟨areaIndex (4,6,8),true,(147953/500000)⟩⟩,
    .regular ⟨.polynomial 38,[412,
    413,
    30],⟨areaIndex (4,7,8),true,(281493/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[487,
    34,
    10,
    449,
    475],⟨areaIndex (1,2,8),true,(21817/200000)⟩⟩,
    .regular ⟨.polynomial 2,[485,
    35,
    5,
    450,
    476],⟨areaIndex (1,7,8),true,(107421/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[478,
    423,
    6,
    434,
    470],⟨areaIndex (2,7,8),true,(97891/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[482,
    47,
    13,
    466,
    483],⟨areaIndex (0,5,8),true,(184383/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[14,
    417,
    457,
    6,
    464],⟨areaIndex (2,8,9),true,(49921/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,8,9),true,(49921/500000)⟩,
    ⟨areaIndex (0,5,8),true,(184383/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97891/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(107421/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(21817/200000)⟩,
    ⟨areaIndex (4,7,8),true,(281493/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(147953/500000)⟩,
    ⟨areaIndex (2,4,8),true,(38077/125000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 6,[13,
    462,
    474,
    49,
    471],⟨areaIndex (0,4,6),true,(27281/250000)⟩⟩,
    .regular ⟨.polynomial 7,[13,
    419,
    459,
    46,
    466],⟨areaIndex (3,8,9),true,(5983/62500)⟩⟩,
    .regular ⟨.polynomial 8,[13,
    420,
    460,
    431,
    427],⟨areaIndex (0,4,9),true,(36653/200000)⟩⟩,
    .regular ⟨.polynomial 9,[12,
    421,
    461,
    8,
    468],⟨areaIndex (7,8,9),true,(47747/500000)⟩⟩,
    .regular ⟨.polynomial 12,[179,
    9,
    345,
    428,
    447],⟨areaIndex (4,5,7),true,(28311/200000)⟩⟩,
    .regular ⟨.polynomial 40,[405,
    10,
    8,
    429,
    448],⟨areaIndex (5,7,8),true,(192713/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[37,
    424,
    13,
    435,
    436],⟨areaIndex (2,4,9),true,(111791/1000000)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    437] ⟨areaIndex (2,3,4),true,(91833/500000)⟩]
def state52 : List Endpoint := [⟨areaIndex (2,3,4),true,(91833/500000)⟩,
    ⟨areaIndex (2,4,9),true,(111791/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(192713/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(28311/200000)⟩,
    ⟨areaIndex (7,8,9),true,(47747/500000)⟩,
    ⟨areaIndex (0,4,9),true,(36653/200000)⟩,
    ⟨areaIndex (3,8,9),true,(5983/62500)⟩,
    ⟨areaIndex (0,4,6),true,(27281/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[499,
    453,
    7,
    498,
    23,
    12,
    15],⟨areaIndex (2,6,8),true,(3362/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[500,
    454,
    8,
    499,
    23,
    27,
    2],⟨areaIndex (2,6,9),true,(82651/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[501,
    455,
    9,
    500,
    19,
    13,
    15],⟨areaIndex (6,7,8),true,(207541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[502,
    456,
    10,
    501,
    19,
    28,
    430],⟨areaIndex (6,7,9),true,(76149/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[495,
    446,
    476,
    494,
    25,
    4,
    47],⟨areaIndex (3,4,6),true,(184131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[496,
    447,
    477,
    495,
    23,
    449,
    8],⟨areaIndex (4,6,7),true,(65981/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[444,
    432,
    12,
    443,
    490,
    482,
    15],⟨areaIndex (0,5,9),true,(156509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[445,
    433,
    13,
    444,
    7,
    22],⟨areaIndex (2,4,9),true,(27949/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,4,9),true,(27949/250000)⟩,
    ⟨areaIndex (0,5,9),true,(156509/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(65981/500000)⟩,
    ⟨areaIndex (3,4,6),true,(184131/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(76149/500000)⟩,
    ⟨areaIndex (6,7,8),true,(207541/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(82651/500000)⟩,
    ⟨areaIndex (2,6,8),true,(3362/15625)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[446,
    434,
    14,
    445,
    3,
    22],⟨areaIndex (4,6,9),true,(27477/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[447,
    435,
    15,
    446,
    444,
    12,
    11],⟨areaIndex (5,7,9),true,(127273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[398,
    434,
    436,
    1,
    360,
    348,
    22],⟨areaIndex (1,2,9),true,(117301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[399,
    435,
    437,
    2,
    360,
    348,
    22],⟨areaIndex (1,7,9),true,(58117/500000)⟩⟩,
    .regular ⟨.polynomial 23,[502,
    482,
    11],⟨areaIndex (0,2,8),true,(25073/62500)⟩⟩,
    .regular ⟨.polynomial 24,[503,
    482,
    11],⟨areaIndex (0,2,9),true,(175651/500000)⟩⟩,
    .regular ⟨.polynomial 25,[21,
    496,
    9],⟨areaIndex (0,3,4),true,(77251/200000)⟩⟩,
    .regular ⟨.polynomial 29,[481,
    20,
    441],⟨areaIndex (0,4,8),true,(73853/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,8),true,(73853/200000)⟩,
    ⟨areaIndex (0,3,4),true,(77251/200000)⟩,
    ⟨areaIndex (0,2,9),true,(175651/500000)⟩,
    ⟨areaIndex (0,2,8),true,(25073/62500)⟩,
    ⟨areaIndex (1,7,9),true,(58117/500000)⟩,
    ⟨areaIndex (1,2,9),true,(117301/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(127273/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(27477/250000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 30,[487,
    486,
    13],⟨areaIndex (0,7,8),true,(393541/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[488,
    486,
    13],⟨areaIndex (0,7,9),true,(169149/500000)⟩⟩,
    .regular ⟨.polynomial 35,[26,
    10,
    444],⟨areaIndex (2,4,8),true,(152319/500000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    456,
    445],⟨areaIndex (3,4,8),true,(4402/15625)⟩⟩,
    .regular ⟨.polynomial 37,[446,
    11,
    444],⟨areaIndex (4,6,8),true,(73977/250000)⟩⟩,
    .regular ⟨.polynomial 38,[447,
    448,
    25],⟨areaIndex (4,7,8),true,(140747/500000)⟩⟩,
    .regular ⟨.polynomial 1,[522,
    32,
    9,
    484,
    510],⟨areaIndex (1,2,8),true,(109089/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[520,
    33,
    6,
    485,
    511],⟨areaIndex (1,7,8),true,(53711/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,7,8),true,(53711/500000)⟩,
    ⟨areaIndex (1,2,8),true,(109089/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(140747/500000)⟩,
    ⟨areaIndex (4,6,8),true,(73977/250000)⟩,
    ⟨areaIndex (3,4,8),true,(4402/15625)⟩,
    ⟨areaIndex (2,4,8),true,(152319/500000)⟩,
    ⟨areaIndex (0,7,9),true,(169149/500000)⟩,
    ⟨areaIndex (0,7,8),true,(393541/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 4,[513,
    458,
    7,
    469,
    505],⟨areaIndex (2,7,8),true,(24473/250000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    451,
    491,
    6,
    498],⟨areaIndex (2,8,9),true,(99847/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[45,
    456,
    19,
    463,
    410],⟨areaIndex (3,5,9),true,(99453/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    497,
    509,
    11,
    506],⟨areaIndex (0,4,6),true,(873/8000)⟩⟩,
    .regular ⟨.polynomial 13,[28,
    454,
    9,
    465,
    466],⟨areaIndex (2,4,9),true,(111801/1000000)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    467] ⟨areaIndex (2,3,4),true,(183679/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[529,
    483,
    2,
    528,
    17,
    7,
    11],⟨areaIndex (2,6,8),true,(215179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[530,
    484,
    3,
    529,
    17,
    20,
    2],⟨areaIndex (2,6,9),true,(165311/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,6,9),true,(165311/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(215179/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(183679/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111801/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(873/8000)⟩,
    ⟨areaIndex (3,5,9),true,(99453/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(99847/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(24473/250000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[531,
    485,
    4,
    530,
    15,
    8,
    10],⟨areaIndex (6,7,8),true,(207543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[532,
    486,
    5,
    531,
    15,
    21,
    460],⟨areaIndex (6,7,9),true,(152299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[525,
    476,
    506,
    524,
    19,
    4,
    77],⟨areaIndex (3,4,6),true,(92067/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[473,
    461,
    41,
    472,
    5,
    16],⟨areaIndex (2,4,9),true,(27951/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[474,
    462,
    42,
    473,
    1,
    15],⟨areaIndex (4,6,9),true,(109909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[425,
    461,
    463,
    0,
    387,
    375,
    14],⟨areaIndex (1,2,9),true,(14663/125000)⟩⟩,
    .regular ⟨.polynomial 23,[528,
    508,
    7],⟨areaIndex (0,2,8),true,(401179/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[529,
    508,
    7],⟨areaIndex (0,2,9),true,(351311/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,9),true,(351311/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(401179/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(14663/125000)⟩,
    ⟨areaIndex (4,6,9),true,(109909/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(27951/250000)⟩,
    ⟨areaIndex (3,4,6),true,(92067/500000)⟩,
    ⟨areaIndex (6,7,9),true,(152299/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(207543/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 25,[12,
    522,
    5],⟨areaIndex (0,3,4),true,(386259/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[512,
    511,
    8],⟨areaIndex (0,7,8),true,(393543/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[513,
    511,
    8],⟨areaIndex (0,7,9),true,(338299/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[17,
    7,
    469],⟨areaIndex (2,4,8),true,(304651/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[470,
    7,
    468],⟨areaIndex (4,6,8),true,(295909/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[545,
    20,
    6,
    507,
    533],⟨areaIndex (1,2,8),true,(109091/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    472,
    512,
    2,
    519],⟨areaIndex (2,8,9),true,(99851/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[6,
    517,
    529,
    31,
    526],⟨areaIndex (0,4,6),true,(54563/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,6),true,(54563/500000)⟩,
    ⟨areaIndex (2,8,9),true,(99851/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(109091/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(295909/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(304651/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(338299/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(393543/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(386259/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 13,[18,
    474,
    4,
    485,
    486],⟨areaIndex (2,4,9),true,(111807/1000000)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [5,
    487] ⟨areaIndex (2,3,4),true,(183687/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[549,
    503,
    2,
    548,
    11,
    4,
    6],⟨areaIndex (2,6,8),true,(43037/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[550,
    504,
    3,
    549,
    11,
    13,
    2],⟨areaIndex (2,6,9),true,(165317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[543,
    494,
    524,
    542,
    11,
    2,
    95],⟨areaIndex (3,4,6),true,(36827/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[491,
    479,
    59,
    490,
    3,
    9],⟨areaIndex (2,4,9),true,(1747/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[442,
    478,
    480,
    17,
    404,
    392,
    8],⟨areaIndex (1,2,9),true,(23461/200000)⟩⟩,
    .regular ⟨.polynomial 42,[7,
    553,
    508],⟨areaIndex (0,1,4),true,(147563/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,1,4),true,(147563/500000)⟩,
    ⟨areaIndex (1,2,9),true,(23461/200000)⟩,
    ⟨areaIndex (2,4,9),true,(1747/15625)⟩,
    ⟨areaIndex (3,4,6),true,(36827/200000)⟩,
    ⟨areaIndex (2,6,9),true,(165317/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(43037/200000)⟩,
    ⟨areaIndex (2,3,4),true,(183687/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(111807/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 23,[546,
    526,
    5],⟨areaIndex (0,2,8),true,(80237/200000)⟩⟩,
    .regular ⟨.polynomial 24,[547,
    526,
    5],⟨areaIndex (0,2,9),true,(351317/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[10,
    540,
    5],⟨areaIndex (0,3,4),true,(386261/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[11,
    530,
    53],⟨areaIndex (0,4,7),true,(41761/125000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    6,
    486],⟨areaIndex (2,4,8),true,(304659/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[561,
    36,
    4,
    523,
    549],⟨areaIndex (1,2,8),true,(109093/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[5,
    488,
    528,
    1,
    535],⟨areaIndex (2,8,9),true,(99853/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[13,
    489,
    2,
    500,
    501],⟨areaIndex (2,4,9),true,(11181/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,4,9),true,(11181/100000)⟩,
    ⟨areaIndex (2,8,9),true,(99853/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(109093/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(304659/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(41761/125000)⟩,
    ⟨areaIndex (0,3,4),true,(386261/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(351317/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(80237/200000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.support 43 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [6,
    541] ⟨areaIndex (0,2,3),true,(16029/100000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    503] ⟨areaIndex (2,3,4),true,(45923/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[565,
    519,
    18,
    564,
    9,
    4,
    5],⟨areaIndex (2,6,8),true,(21519/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[566,
    520,
    19,
    565,
    9,
    12,
    3],⟨areaIndex (2,6,9),true,(165321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[559,
    510,
    540,
    558,
    9,
    2,
    111],⟨areaIndex (3,4,6),true,(23017/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[507,
    495,
    75,
    506,
    3,
    8],⟨areaIndex (2,4,9),true,(111811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[508,
    496,
    76,
    507,
    1,
    25],⟨areaIndex (4,6,9),true,(10991/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[459,
    495,
    497,
    0,
    421,
    409,
    9],⟨areaIndex (1,2,9),true,(117307/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (1,2,9),true,(117307/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(10991/100000)⟩,
    ⟨areaIndex (2,4,9),true,(111811/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(23017/125000)⟩,
    ⟨areaIndex (2,6,9),true,(165321/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(21519/100000)⟩,
    ⟨areaIndex (2,3,4),true,(45923/250000)⟩,
    ⟨areaIndex (0,2,3),true,(16029/100000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 23,[562,
    542,
    5],⟨areaIndex (0,2,8),true,(40119/100000)⟩⟩,
    .regular ⟨.polynomial 24,[563,
    542,
    5],⟨areaIndex (0,2,9),true,(351321/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[26,
    556,
    5],⟨areaIndex (0,3,4),true,(193131/500000)⟩⟩,
    .regular ⟨.polynomial 35,[12,
    5,
    501],⟨areaIndex (2,4,8),true,(38083/125000)⟩⟩,
    .regular ⟨.polynomial 37,[502,
    5,
    500],⟨areaIndex (4,6,8),true,(29591/100000)⟩⟩,
    .regular ⟨.polynomial 1,[577,
    52,
    4,
    539,
    565],⟨areaIndex (1,2,8),true,(54547/500000)⟩⟩,
    .regular ⟨.polynomial 44,[13,
    512,
    98,
    523,
    559],⟨areaIndex (2,3,8),true,(27929/250000)⟩⟩,
    .regular ⟨.polynomial 39,[571,
    63,
    6,
    555,
    572],⟨areaIndex (0,5,8),true,(46097/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,5,8),true,(46097/250000)⟩,
    ⟨areaIndex (2,3,8),true,(27929/250000)⟩,
    ⟨areaIndex (1,2,8),true,(54547/500000)⟩,
    ⟨areaIndex (4,6,8),true,(29591/100000)⟩,
    ⟨areaIndex (2,4,8),true,(38083/125000)⟩,
    ⟨areaIndex (0,3,4),true,(193131/500000)⟩,
    ⟨areaIndex (0,2,9),true,(351321/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(40119/100000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 5,[7,
    506,
    546,
    4,
    553],⟨areaIndex (2,8,9),true,(49927/500000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    507,
    5,
    518,
    519],⟨areaIndex (2,4,9),true,(27953/250000)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [6,
    520] ⟨areaIndex (2,3,4),true,(36739/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[582,
    536,
    35,
    581,
    10,
    5,
    7],⟨areaIndex (2,6,8),true,(26899/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[583,
    537,
    36,
    582,
    10,
    12,
    2],⟨areaIndex (2,6,9),true,(165323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[576,
    527,
    557,
    575,
    10,
    2,
    128],⟨areaIndex (3,4,6),true,(184137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[524,
    512,
    92,
    523,
    570,
    562,
    6],⟨areaIndex (0,5,9),true,(15651/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[525,
    513,
    93,
    524,
    4,
    11],⟨areaIndex (2,4,9),true,(111813/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,4,9),true,(111813/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(15651/100000)⟩,
    ⟨areaIndex (3,4,6),true,(184137/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(165323/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(26899/125000)⟩,
    ⟨areaIndex (2,3,4),true,(36739/200000)⟩,
    ⟨areaIndex (2,4,9),true,(27953/250000)⟩,
    ⟨areaIndex (2,8,9),true,(49927/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 23,[578,
    558,
    4],⟨areaIndex (0,2,8),true,(50149/125000)⟩⟩,
    .regular ⟨.polynomial 24,[579,
    558,
    4],⟨areaIndex (0,2,9),true,(351323/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    572,
    4],⟨areaIndex (0,3,4),true,(386263/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[10,
    3,
    517],⟨areaIndex (2,4,8),true,(304667/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    518,
    558,
    0,
    565],⟨areaIndex (2,8,9),true,(19971/200000)⟩⟩,
    .regular ⟨.polynomial 45,[443,
    525,
    276,
    1,
    544],⟨areaIndex (2,4,5),true,(151653/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[11,
    520,
    2,
    531,
    532],⟨areaIndex (2,4,9),true,(55907/500000)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    533] ⟨areaIndex (2,3,4),true,(183697/1000000)⟩]
def state64 : List Endpoint := [⟨areaIndex (2,3,4),true,(183697/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(55907/500000)⟩,
    ⟨areaIndex (2,4,5),true,(151653/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(19971/200000)⟩,
    ⟨areaIndex (2,4,8),true,(304667/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(386263/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(351323/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(50149/125000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[595,
    549,
    48,
    594,
    7,
    18,
    4],⟨areaIndex (2,6,8),true,(215193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[596,
    550,
    49,
    595,
    7,
    25,
    2],⟨areaIndex (2,6,9),true,(41331/250000)⟩⟩,
    .regular ⟨.polynomial 23,[588,
    568,
    1],⟨areaIndex (0,2,8),true,(401193/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[589,
    568,
    1],⟨areaIndex (0,2,9),true,(87831/250000)⟩⟩,
    .regular ⟨.polynomial 35,[7,
    5,
    526],⟨areaIndex (2,4,8),true,(304669/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[566,
    7,
    421,
    5,
    565],⟨areaIndex (2,3,5),true,(100483/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[6,
    528,
    1,
    539,
    540],⟨areaIndex (2,4,9),true,(22363/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[602,
    556,
    55,
    601,
    4,
    25,
    2],⟨areaIndex (2,6,8),true,(107597/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,6,8),true,(107597/500000)⟩,
    ⟨areaIndex (2,4,9),true,(22363/200000)⟩,
    ⟨areaIndex (2,3,5),true,(100483/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(304669/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(87831/250000)⟩,
    ⟨areaIndex (0,2,8),true,(401193/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(41331/250000)⟩,
    ⟨areaIndex (2,6,8),true,(215193/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[603,
    557,
    56,
    602,
    4,
    32,
    1],⟨areaIndex (2,6,9),true,(6613/40000)⟩⟩,
    .regular ⟨.polynomial 23,[595,
    575,
    1],⟨areaIndex (0,2,8),true,(200597/500000)⟩⟩,
    .regular ⟨.polynomial 24,[596,
    575,
    1],⟨areaIndex (0,2,9),true,(14053/40000)⟩⟩,
    .regular ⟨.polynomial 35,[14,
    4,
    533],⟨areaIndex (2,4,8),true,(30467/100000)⟩⟩,
    .regular ⟨.polynomial 1,[608,
    83,
    2,
    570,
    596],⟨areaIndex (1,2,8),true,(21819/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[608,
    562,
    61,
    607,
    3,
    0,
    1],⟨areaIndex (2,6,8),true,(43039/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[498,
    534,
    536,
    39,
    460,
    448,
    1],⟨areaIndex (1,2,9),true,(29327/250000)⟩⟩,
    .regular ⟨.polynomial 23,[601,
    581,
    1],⟨areaIndex (0,2,8),true,(80239/200000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,2,8),true,(80239/200000)⟩,
    ⟨areaIndex (1,2,9),true,(29327/250000)⟩,
    ⟨areaIndex (2,6,8),true,(43039/200000)⟩,
    ⟨areaIndex (1,2,8),true,(21819/200000)⟩,
    ⟨areaIndex (2,4,8),true,(30467/100000)⟩,
    ⟨areaIndex (0,2,9),true,(14053/40000)⟩,
    ⟨areaIndex (0,2,8),true,(200597/500000)⟩,
    ⟨areaIndex (2,6,9),true,(6613/40000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 5,[0,
    538,
    578,
    4,
    585],⟨areaIndex (2,8,9),true,(6241/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[612,
    566,
    65,
    611,
    6,
    2,
    10],⟨areaIndex (2,6,9),true,(82663/500000)⟩⟩,
    .regular ⟨.polynomial 24,[604,
    583,
    0],⟨areaIndex (0,2,9),true,(175663/500000)⟩⟩,
    .regular ⟨.polynomial 35,[2,
    12,
    541],⟨areaIndex (2,4,8),true,(304671/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[466,
    548,
    299,
    0,
    567],⟨areaIndex (2,4,5),true,(30331/200000)⟩⟩,
    .regular ⟨.polynomial 47,[8,
    549,
    525,
    1,
    568],⟨areaIndex (2,5,8),true,(20767/100000)⟩⟩,
    .support 43 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [3,
    595] ⟨areaIndex (0,2,3),true,(80147/500000)⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    557] ⟨areaIndex (2,3,4),true,(183699/1000000)⟩]
def state67 : List Endpoint := [⟨areaIndex (2,3,4),true,(183699/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(80147/500000)⟩,
    ⟨areaIndex (2,5,8),true,(20767/100000)⟩,
    ⟨areaIndex (2,4,5),true,(30331/200000)⟩,
    ⟨areaIndex (2,4,8),true,(304671/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(175663/500000)⟩,
    ⟨areaIndex (2,6,9),true,(82663/500000)⟩,
    ⟨areaIndex (2,8,9),true,(6241/62500)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[558,
    546,
    126,
    557,
    0,
    4],⟨areaIndex (2,4,9),true,(13977/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[559,
    547,
    127,
    558,
    19,
    4,
    3],⟨areaIndex (2,5,9),true,(34271/250000)⟩⟩,
    .regular ⟨.polynomial 35,[9,
    1,
    548],⟨areaIndex (2,4,8),true,(9521/31250)⟩⟩,
    .support 21 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [0,
    561] ⟨areaIndex (2,3,4),true,(1837/10000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[623,
    577,
    76,
    622,
    12,
    15,
    1],⟨areaIndex (2,6,8),true,(53799/250000)⟩⟩,
    .regular ⟨.polynomial 23,[615,
    595,
    0],⟨areaIndex (0,2,8),true,(100299/250000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,2,8),true,(100299/250000)⟩,
    ⟨areaIndex (2,6,8),true,(53799/250000)⟩,
    ⟨areaIndex (2,3,4),true,(1837/10000)⟩,
    ⟨areaIndex (2,4,8),true,(9521/31250)⟩,
    ⟨areaIndex (2,5,9),true,(34271/250000)⟩,
    ⟨areaIndex (2,4,9),true,(13977/125000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def bounds : List Endpoint := state68

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage24Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed76 S ht hg hbox hs,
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
  exact h69

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,5,8),false,(17407655993/62500000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound274 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(38171/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound336 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,9),false,(465137/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,4),true,(2973/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound396 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(2973/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound464 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(18837/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound466 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(18837/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound753 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(318867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,9),true,(33109/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1004 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (5,6,9),true,(119539/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1073 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(15527/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1079 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(53001/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1089 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(146001/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1094 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(197479/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1095 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(340903/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1111 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,8,9),true,(5983/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1113 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (7,8,9),true,(47747/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1151 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (5,7,9),true,(127273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1153 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(58117/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1162 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,8),true,(73853/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1166 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,4,8),true,(4402/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1168 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,7,8),true,(140747/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1174 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,7,8),true,(24473/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1177 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,5,9),true,(99453/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1218 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(393543/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(338299/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1253 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,4),true,(147563/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1259 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(41761/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1290 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,6,8),true,(29591/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1293 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,8),true,(27929/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,5,9),true,(15651/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1319 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(386263/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(29327/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1363 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,8,9),true,(6241/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1365 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(175663/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1369 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,3),true,(80147/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1372 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,5,9),true,(34271/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1373 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(9521/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(1837/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1379 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(100299/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Areas
