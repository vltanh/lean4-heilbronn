module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage73Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage74Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 74 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage74Areas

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
local notation "facts" => Context26.facts

theorem previous73 (hg : AllHold (SFact.Holds W) Context26.given) :
    AllHold (SFact.Holds W) Context25.given := by
  have hn : Context25.given.all (Context26.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(90256329333/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (90256329333/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(323659/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound739 S ht (previous73 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(24619069/31250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (24619069/31250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(55889/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound856 S ht (previous73 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(349637/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound854 S ht (previous73 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(110793/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound347 S ht (previous73 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(62083/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound689 S ht (previous73 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(3237/10000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound510 S ht (previous73 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound366 S ht (previous73 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(193447/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound858 S ht (previous73 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(39023/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound784 S ht (previous73 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(163617/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound821 S ht (previous73 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(50683/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound797 S ht (previous73 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(26781058863/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (26781058863/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(154203/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound785 S ht (previous73 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(61203/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound759 S ht (previous73 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(55601/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound825 S ht (previous73 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(160099/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound638 S ht (previous73 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),false,(5854421091/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,7) false false [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5])] (5854421091/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(60877/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound855 S ht (previous73 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(154063/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound787 S ht (previous73 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (201559686217/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(15993/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound818 S ht (previous73 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (3682767397/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(107337176733/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (107337176733/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(65479/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound707 S ht (previous73 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(4205593/10000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (4205593/10000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(94417/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound798 S ht (previous73 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound328 S ht (previous73 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(126493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound678 S ht (previous73 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound241 S ht (previous73 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(66859/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound839 S ht (previous73 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(13461/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound859 S ht (previous73 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound250 S ht (previous73 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound331 S ht (previous73 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(132611/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound816 S ht (previous73 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound364 S ht (previous73 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage73Areas.bound333 S ht (previous73 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given)
    (hbox : Box.Holds Stage74Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(357633/500000)⟩,
    ⟨areaIndex (5,8,9),false,(7619/25000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(132611/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),false,(308519/500000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(733/3125)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(13461/125000)⟩,
    ⟨areaIndex (4,6,9),true,(66859/500000)⟩,
    ⟨areaIndex (4,6,8),false,(61731/125000)⟩,
    ⟨areaIndex (4,5,9),true,(126493/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(17/32)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,7),true,(94417/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(65479/500000)⟩,
    ⟨areaIndex (2,7,8),false,(107337176733/250000000000)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(15993/100000)⟩,
    ⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩,
    ⟨areaIndex (1,5,9),true,(154063/500000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,8),true,(60877/200000)⟩,
    ⟨areaIndex (1,5,7),false,(5854421091/6250000000)⟩,
    ⟨areaIndex (1,5,7),true,(160099/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,8),true,(55601/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,9),true,(61203/500000)⟩,
    ⟨areaIndex (1,3,8),true,(154203/500000)⟩,
    ⟨areaIndex (1,3,7),false,(26781058863/62500000000)⟩,
    ⟨areaIndex (1,3,7),true,(50683/500000)⟩,
    ⟨areaIndex (1,3,5),true,(163617/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(39023/125000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(193447/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(182181/250000)⟩,
    ⟨areaIndex (0,5,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,7),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,8),true,(3237/10000)⟩,
    ⟨areaIndex (0,4,7),false,(216737/250000)⟩,
    ⟨areaIndex (0,4,7),true,(62083/200000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(110793/250000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(349637/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(55889/500000)⟩,
    ⟨areaIndex (0,3,4),false,(24619069/31250000)⟩,
    ⟨areaIndex (0,3,4),true,(323659/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(90256329333/200000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,7,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,7,8) 9
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (4,7,8) 9
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (5,7,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨1,2,5,7,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨1,4,5,7,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,4,6,7)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,4,6,8)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,4,6,9)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,7,8,9)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,5,6,7)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,7,8,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (5,7,8,9)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨0,1,3,4,8⟩
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨8,0,1,3,4⟩
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨8,0,1,3,6⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨0,1,4,7,8⟩
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def terms21 : SignedPoly := [((1),[(0,7,8),
    (2,7,8)]),
    ((-1023/1000),[(0,7,8)]),
    ((1023/1000),[(0,2,8)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,3,8,9)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,2,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,5,6,8)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (3,6,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (4,7,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def terms28 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause28 : Clause := [(terms28.index facts).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation29 : Relation := .affine (1,5,6,9)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨7,2,3,5,8⟩
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,3,8,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨7,1,2,3,5⟩
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (1,3,5,6)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def terms38 : SignedPoly := [((1),[(5,7,8),
    (2,7,8)]),
    ((-1023/1000),[(5,7,8)]),
    ((-1023/1000),[(2,5,8)])]
def clause38 : Clause := [(terms38.index facts).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation39 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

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
    clause39]

def steps0 : List Step := [.regular ⟨.polynomial 0,[60,
    0,
    59],⟨areaIndex (0,7,8),true,(379447/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[40,
    1,
    39],⟨areaIndex (1,7,8),true,(34593/100000)⟩⟩,
    .regular ⟨.polynomial 2,[14,
    2,
    13],⟨areaIndex (4,7,8),true,(36711/125000)⟩⟩,
    .regular ⟨.polynomial 3,[8,
    3,
    7],⟨areaIndex (5,7,8),true,(318611/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[74,
    3,
    73,
    65,
    70],⟨areaIndex (0,6,7),true,(94369/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[62,
    3,
    61,
    48,
    49],⟨areaIndex (1,2,8),true,(145511/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[56,
    4,
    54,
    51,
    48],⟨areaIndex (1,4,7),true,(167727/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[57,
    4,
    0,
    23,
    54],⟨areaIndex (4,5,7),true,(129237/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,5,7),true,(129237/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(167727/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(145511/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(94369/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(318611/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(36711/125000)⟩,
    ⟨areaIndex (1,7,8),true,(34593/100000)⟩,
    ⟨areaIndex (0,7,8),true,(379447/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[91,
    57,
    78,
    90,
    81,
    60,
    35],⟨areaIndex (3,6,8),true,(9363/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[87,
    40,
    74,
    86,
    78,
    41,
    1],⟨areaIndex (4,6,7),true,(126749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[74,
    19,
    5,
    75,
    77,
    26,
    7],⟨areaIndex (4,6,8),true,(34819/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[74,
    19,
    72,
    76,
    92,
    56,
    9],⟨areaIndex (1,6,7),true,(18063/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[52,
    12,
    50,
    51,
    94,
    7,
    73],⟨areaIndex (0,6,9),true,(93157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[39,
    24,
    30,
    38,
    87,
    82,
    12],⟨areaIndex (0,7,9),true,(107447/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[40,
    25,
    31,
    39,
    37,
    6,
    10],⟨areaIndex (5,7,9),true,(151693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[37,
    19,
    32,
    36,
    73,
    72,
    9],⟨areaIndex (1,2,9),true,(68159/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,2,9),true,(68159/500000)⟩,
    ⟨areaIndex (5,7,9),true,(151693/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(107447/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93157/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(18063/125000)⟩,
    ⟨areaIndex (4,6,8),true,(34819/250000)⟩,
    ⟨areaIndex (4,6,7),true,(126749/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9363/31250)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[38,
    20,
    33,
    37,
    70,
    61,
    14],⟨areaIndex (1,7,9),true,(10953/62500)⟩⟩,
    .regular ⟨.polynomial 8,[87,
    12,
    7],⟨areaIndex (0,4,7),true,(157059/500000)⟩⟩,
    .regular ⟨.polynomial 9,[88,
    79,
    7],⟨areaIndex (0,4,8),true,(81319/250000)⟩⟩,
    .regular ⟨.polynomial 10,[89,
    6,
    32],⟨areaIndex (0,4,9),true,(2559/8000)⟩⟩,
    .regular ⟨.polynomial 11,[79,
    6,
    20],⟨areaIndex (0,7,8),true,(200447/500000)⟩⟩,
    .regular ⟨.polynomial 12,[67,
    9,
    30],⟨areaIndex (1,5,7),true,(41313/125000)⟩⟩,
    .regular ⟨.polynomial 13,[60,
    5,
    22],⟨areaIndex (1,7,8),true,(11289/31250)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    8,
    23],⟨areaIndex (5,7,8),true,(337693/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,7,8),true,(337693/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(11289/31250)⟩,
    ⟨areaIndex (1,5,7),true,(41313/125000)⟩,
    ⟨areaIndex (0,7,8),true,(200447/500000)⟩,
    ⟨areaIndex (0,4,9),true,(2559/8000)⟩,
    ⟨areaIndex (0,4,8),true,(81319/250000)⟩,
    ⟨areaIndex (0,4,7),true,(157059/500000)⟩,
    ⟨areaIndex (1,7,9),true,(10953/62500)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 15,[109,
    5,
    108,
    97,
    99],⟨areaIndex (0,1,8),true,(162221/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    52,
    6,
    77,
    97],⟨areaIndex (1,4,8),true,(22323/100000)⟩⟩,
    .regular ⟨.polynomial 17,[1,
    17,
    87,
    78,
    98],⟨areaIndex (1,6,8),true,(118511/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[111,
    6,
    108,
    8,
    95],⟨areaIndex (0,1,8),true,(40977/250000)⟩⟩,
    .regular ⟨.polynomial 19,[8,
    46,
    14,
    53,
    99],⟨areaIndex (4,7,9),true,(112221/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    46,
    88,
    54,
    39],⟨areaIndex (0,3,9),true,(163699/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[100,
    9,
    12,
    91,
    96],⟨areaIndex (0,6,7),true,(9781/100000)⟩⟩,
    .regular ⟨.polynomial 5,[88,
    8,
    87,
    74,
    75],⟨areaIndex (1,2,8),true,(18827/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,8),true,(18827/125000)⟩,
    ⟨areaIndex (0,6,7),true,(9781/100000)⟩,
    ⟨areaIndex (0,3,9),true,(163699/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(112221/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(40977/250000)⟩,
    ⟨areaIndex (1,6,8),true,(118511/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(22323/100000)⟩,
    ⟨areaIndex (0,1,8),true,(162221/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 6,[82,
    9,
    6,
    10,
    74],⟨areaIndex (1,4,7),true,(87283/500000)⟩⟩,
    .regular ⟨.polynomial 7,[83,
    30,
    0,
    49,
    80],⟨areaIndex (4,5,7),true,(813/6250)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [13,
    63] ⟨areaIndex (0,2,8),true,(727/3125)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[118,
    84,
    105,
    117,
    5,
    86,
    60],⟨areaIndex (3,6,9),true,(113629/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[114,
    67,
    101,
    113,
    18,
    68,
    2],⟨areaIndex (4,6,7),true,(127353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[101,
    46,
    6,
    102,
    18,
    53,
    34],⟨areaIndex (4,6,8),true,(27889/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[102,
    47,
    7,
    103,
    18,
    53,
    9],⟨areaIndex (4,6,9),true,(68053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[102,
    47,
    100,
    104,
    120,
    17,
    16],⟨areaIndex (1,6,7),true,(147253/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,7),true,(147253/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(68053/500000)⟩,
    ⟨areaIndex (4,6,8),true,(27889/200000)⟩,
    ⟨areaIndex (4,6,7),true,(127353/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(113629/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(727/3125)⟩,
    ⟨areaIndex (4,5,7),true,(813/6250)⟩,
    ⟨areaIndex (1,4,7),true,(87283/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[102,
    46,
    27,
    105,
    126,
    97,
    24],⟨areaIndex (1,2,6),true,(126547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[81,
    41,
    79,
    24,
    123,
    10,
    102],⟨areaIndex (0,6,9),true,(46777/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[68,
    53,
    59,
    67,
    127,
    126,
    14],⟨areaIndex (0,1,9),true,(149811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[69,
    54,
    60,
    68,
    123,
    122,
    8],⟨areaIndex (0,2,9),true,(16501/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[70,
    55,
    61,
    69,
    118,
    26,
    23],⟨areaIndex (0,7,9),true,(44091/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[71,
    56,
    62,
    70,
    68,
    11,
    21],⟨areaIndex (5,7,9),true,(156099/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[68,
    50,
    63,
    67,
    104,
    103,
    14],⟨areaIndex (1,2,9),true,(34283/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[69,
    51,
    64,
    68,
    101,
    25,
    24],⟨areaIndex (1,7,9),true,(89667/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,9),true,(89667/500000)⟩,
    ⟨areaIndex (1,2,9),true,(34283/250000)⟩,
    ⟨areaIndex (5,7,9),true,(156099/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(44091/200000)⟩,
    ⟨areaIndex (0,2,9),true,(16501/100000)⟩,
    ⟨areaIndex (0,1,9),true,(149811/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(46777/500000)⟩,
    ⟨areaIndex (1,2,6),true,(126547/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 22,[107,
    18,
    65],⟨areaIndex (0,3,8),true,(349699/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[119,
    18,
    12],⟨areaIndex (0,4,7),true,(318163/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[120,
    111,
    12],⟨areaIndex (0,4,8),true,(65089/200000)⟩⟩,
    .regular ⟨.polynomial 10,[121,
    9,
    12],⟨areaIndex (0,4,9),true,(16133/50000)⟩⟩,
    .regular ⟨.polynomial 11,[111,
    7,
    52],⟨areaIndex (0,7,8),true,(81291/200000)⟩⟩,
    .regular ⟨.polynomial 23,[99,
    12,
    84],⟨areaIndex (1,2,5),true,(312547/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[100,
    14,
    63],⟨areaIndex (1,5,7),true,(333253/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[101,
    28,
    63],⟨areaIndex (1,5,8),true,(304511/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,8),true,(304511/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(333253/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312547/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(81291/200000)⟩,
    ⟨areaIndex (0,4,9),true,(16133/50000)⟩,
    ⟨areaIndex (0,4,8),true,(65089/200000)⟩,
    ⟨areaIndex (0,4,7),true,(318163/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(349699/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 13,[94,
    8,
    56],⟨areaIndex (1,7,8),true,(182667/500000)⟩⟩,
    .regular ⟨.polynomial 25,[74,
    21,
    58],⟨areaIndex (3,6,8),true,(299629/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[69,
    29,
    58],⟨areaIndex (4,7,8),true,(298221/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[63,
    13,
    59],⟨areaIndex (5,7,8),true,(342099/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[32,
    87,
    9,
    112,
    132],⟨areaIndex (1,4,8),true,(224031/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[33,
    3,
    122,
    113,
    133],⟨areaIndex (1,6,8),true,(119289/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[146,
    9,
    143,
    11,
    130],⟨areaIndex (0,1,8),true,(41429/250000)⟩⟩,
    .regular ⟨.polynomial 27,[143,
    82,
    14,
    99,
    98],⟨areaIndex (0,3,7),true,(111793/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,7),true,(111793/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(41429/250000)⟩,
    ⟨areaIndex (1,6,8),true,(119289/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(224031/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(342099/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(298221/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(299629/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(182667/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 19,[12,
    82,
    19,
    89,
    135],⟨areaIndex (4,7,9),true,(113973/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[13,
    82,
    124,
    90,
    75],⟨areaIndex (0,3,9),true,(164803/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[136,
    13,
    16,
    127,
    132],⟨areaIndex (0,6,7),true,(24781/250000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    10,
    123,
    11,
    111],⟨areaIndex (1,2,8),true,(38033/250000)⟩⟩,
    .regular ⟨.polynomial 6,[118,
    11,
    7,
    13,
    110],⟨areaIndex (1,4,7),true,(176587/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[119,
    10,
    0,
    85,
    116],⟨areaIndex (4,5,7),true,(33001/250000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [17,
    99] ⟨areaIndex (0,2,8),true,(235867/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [27,
    142] ⟨areaIndex (0,2,3),true,(46763/500000)⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,3),true,(46763/500000)⟩,
    ⟨areaIndex (0,2,8),true,(235867/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(33001/250000)⟩,
    ⟨areaIndex (1,4,7),true,(176587/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(38033/250000)⟩,
    ⟨areaIndex (0,6,7),true,(24781/250000)⟩,
    ⟨areaIndex (0,3,9),true,(164803/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(113973/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[155,
    121,
    142,
    154,
    6,
    123,
    97],⟨areaIndex (3,6,9),true,(113857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[151,
    104,
    138,
    150,
    23,
    105,
    3],⟨areaIndex (4,6,7),true,(32037/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[138,
    83,
    7,
    139,
    23,
    90,
    15],⟨areaIndex (4,6,8),true,(139949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[139,
    84,
    8,
    140,
    23,
    90,
    10],⟨areaIndex (4,6,9),true,(13779/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[139,
    84,
    137,
    141,
    157,
    21,
    19],⟨areaIndex (1,6,7),true,(73993/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[140,
    85,
    138,
    142,
    34,
    118,
    115],⟨areaIndex (1,6,9),true,(122171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[140,
    84,
    36,
    143,
    164,
    24,
    31],⟨areaIndex (1,2,6),true,(126817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[119,
    79,
    117,
    31,
    161,
    12,
    140],⟨areaIndex (0,6,9),true,(46853/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,9),true,(46853/500000)⟩,
    ⟨areaIndex (1,2,6),true,(126817/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(122171/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(73993/500000)⟩,
    ⟨areaIndex (4,6,9),true,(13779/100000)⟩,
    ⟨areaIndex (4,6,8),true,(139949/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(32037/250000)⟩,
    ⟨areaIndex (3,6,9),true,(113857/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[106,
    91,
    97,
    105,
    165,
    164,
    17],⟨areaIndex (0,1,9),true,(15021/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[107,
    92,
    98,
    106,
    9,
    160,
    10],⟨areaIndex (0,2,9),true,(166017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[108,
    93,
    99,
    107,
    18,
    32,
    29],⟨areaIndex (0,7,9),true,(55647/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[109,
    94,
    100,
    108,
    106,
    13,
    23],⟨areaIndex (5,7,9),true,(157499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[106,
    88,
    101,
    105,
    142,
    30,
    16],⟨areaIndex (1,2,9),true,(137431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[107,
    89,
    102,
    106,
    139,
    30,
    28],⟨areaIndex (1,7,9),true,(180423/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[145,
    20,
    103],⟨areaIndex (0,3,8),true,(350803/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[157,
    20,
    13],⟨areaIndex (0,4,7),true,(20017/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,7),true,(20017/62500)⟩,
    ⟨areaIndex (0,3,8),true,(350803/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(180423/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(137431/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(157499/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(55647/250000)⟩,
    ⟨areaIndex (0,2,9),true,(166017/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(15021/100000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 9,[158,
    149,
    13],⟨areaIndex (0,4,8),true,(325949/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[159,
    9,
    13],⟨areaIndex (0,4,9),true,(20281/62500)⟩⟩,
    .regular ⟨.polynomial 11,[149,
    7,
    90],⟨areaIndex (0,7,8),true,(102147/250000)⟩⟩,
    .regular ⟨.polynomial 23,[137,
    12,
    122],⟨areaIndex (1,2,5),true,(312817/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[138,
    15,
    101],⟨areaIndex (1,5,7),true,(166993/500000)⟩⟩,
    .regular ⟨.polynomial 24,[139,
    31,
    101],⟨areaIndex (1,5,8),true,(305289/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[140,
    16,
    100],⟨areaIndex (1,5,9),true,(308171/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[133,
    9,
    95],⟨areaIndex (1,7,8),true,(366423/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,7,8),true,(366423/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(308171/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(305289/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(166993/500000)⟩,
    ⟨areaIndex (1,2,5),true,(312817/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(102147/250000)⟩,
    ⟨areaIndex (0,4,9),true,(20281/62500)⟩,
    ⟨areaIndex (0,4,8),true,(325949/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 25,[113,
    23,
    97],⟨areaIndex (3,6,8),true,(299857/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[108,
    32,
    97],⟨areaIndex (4,7,8),true,(299973/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[102,
    14,
    98],⟨areaIndex (5,7,8),true,(343499/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    126,
    10,
    151,
    171],⟨areaIndex (1,4,8),true,(225043/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[37,
    3,
    161,
    152,
    172],⟨areaIndex (1,6,8),true,(60089/500000)⟩⟩,
    .regular ⟨.polynomial 18,[185,
    10,
    182,
    12,
    169],⟨areaIndex (0,1,8),true,(20807/125000)⟩⟩,
    .regular ⟨.polynomial 27,[30,
    121,
    15,
    138,
    137],⟨areaIndex (0,3,7),true,(22441/200000)⟩⟩,
    .regular ⟨.polynomial 19,[13,
    121,
    20,
    128,
    174],⟨areaIndex (4,7,9),true,(57403/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,7,9),true,(57403/500000)⟩,
    ⟨areaIndex (0,3,7),true,(22441/200000)⟩,
    ⟨areaIndex (0,1,8),true,(20807/125000)⟩,
    ⟨areaIndex (1,6,8),true,(60089/500000)⟩,
    ⟨areaIndex (1,4,8),true,(225043/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(343499/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(299973/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(299857/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 20,[14,
    121,
    163,
    129,
    114],⟨areaIndex (0,3,9),true,(165531/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[175,
    14,
    17,
    166,
    171],⟨areaIndex (0,6,7),true,(12463/125000)⟩⟩,
    .regular ⟨.polynomial 5,[14,
    10,
    162,
    12,
    150],⟨areaIndex (1,2,8),true,(76339/500000)⟩⟩,
    .regular ⟨.polynomial 30,[12,
    124,
    145,
    128,
    110],⟨areaIndex (1,3,9),true,(6121/50000)⟩⟩,
    .regular ⟨.polynomial 6,[158,
    12,
    8,
    15,
    150],⟨areaIndex (1,4,7),true,(177393/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[159,
    11,
    0,
    125,
    156],⟨areaIndex (4,5,7),true,(132751/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[146,
    11,
    140,
    129,
    139],⟨areaIndex (3,5,7),true,(23637/250000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [20,
    140] ⟨areaIndex (0,2,8),true,(47421/200000)⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,8),true,(47421/200000)⟩,
    ⟨areaIndex (3,5,7),true,(23637/250000)⟩,
    ⟨areaIndex (4,5,7),true,(132751/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(177393/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(6121/50000)⟩,
    ⟨areaIndex (1,2,8),true,(76339/500000)⟩,
    ⟨areaIndex (0,6,7),true,(12463/125000)⟩,
    ⟨areaIndex (0,3,9),true,(165531/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [30,
    183] ⟨areaIndex (0,2,3),true,(94097/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[196,
    162,
    183,
    195,
    8,
    5,
    138],⟨areaIndex (3,6,9),true,(11401/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[192,
    145,
    179,
    191,
    26,
    146,
    4],⟨areaIndex (4,6,7),true,(8033/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[179,
    124,
    9,
    180,
    26,
    131,
    17],⟨areaIndex (4,6,8),true,(140191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[180,
    125,
    10,
    181,
    26,
    131,
    12],⟨areaIndex (4,6,9),true,(34661/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[180,
    125,
    178,
    182,
    198,
    24,
    21],⟨areaIndex (1,6,7),true,(74091/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[181,
    126,
    179,
    183,
    37,
    23,
    156],⟨areaIndex (1,6,9),true,(122219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[181,
    125,
    39,
    184,
    205,
    27,
    34],⟨areaIndex (1,2,6),true,(15867/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,2,6),true,(15867/125000)⟩,
    ⟨areaIndex (1,6,9),true,(122219/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(74091/500000)⟩,
    ⟨areaIndex (4,6,9),true,(34661/250000)⟩,
    ⟨areaIndex (4,6,8),true,(140191/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(8033/62500)⟩,
    ⟨areaIndex (3,6,9),true,(11401/100000)⟩,
    ⟨areaIndex (0,2,3),true,(94097/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[160,
    120,
    158,
    34,
    202,
    14,
    181],⟨areaIndex (0,6,9),true,(93773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[147,
    132,
    138,
    146,
    206,
    205,
    19],⟨areaIndex (0,1,9),true,(75187/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[148,
    133,
    139,
    147,
    9,
    201,
    10],⟨areaIndex (0,2,9),true,(166609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[149,
    134,
    140,
    148,
    20,
    35,
    32],⟨areaIndex (0,7,9),true,(55939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[150,
    135,
    141,
    149,
    13,
    14,
    25],⟨areaIndex (5,7,9),true,(158047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[147,
    129,
    142,
    146,
    183,
    33,
    18],⟨areaIndex (1,2,9),true,(68781/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[148,
    130,
    143,
    147,
    180,
    33,
    30],⟨areaIndex (1,7,9),true,(90357/500000)⟩⟩,
    .regular ⟨.polynomial 22,[186,
    22,
    144],⟨areaIndex (0,3,8),true,(351531/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,8),true,(351531/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(90357/500000)⟩,
    ⟨areaIndex (1,2,9),true,(68781/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158047/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(55939/250000)⟩,
    ⟨areaIndex (0,2,9),true,(166609/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(75187/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93773/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 8,[198,
    22,
    13],⟨areaIndex (0,4,7),true,(20077/62500)⟩⟩,
    .regular ⟨.polynomial 9,[199,
    190,
    13],⟨areaIndex (0,4,8),true,(326191/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[200,
    9,
    13],⟨areaIndex (0,4,9),true,(325417/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[190,
    7,
    131],⟨areaIndex (0,7,8),true,(102439/250000)⟩⟩,
    .regular ⟨.polynomial 23,[178,
    12,
    163],⟨areaIndex (1,2,5),true,(39117/125000)⟩⟩,
    .regular ⟨.polynomial 32,[171,
    25,
    150],⟨areaIndex (1,3,8),true,(15421/50000)⟩⟩,
    .regular ⟨.polynomial 12,[180,
    16,
    143],⟨areaIndex (1,5,7),true,(167091/500000)⟩⟩,
    .regular ⟨.polynomial 24,[181,
    34,
    143],⟨areaIndex (1,5,8),true,(153089/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,5,8),true,(153089/500000)⟩,
    ⟨areaIndex (1,5,7),true,(167091/500000)⟩,
    ⟨areaIndex (1,3,8),true,(15421/50000)⟩,
    ⟨areaIndex (1,2,5),true,(39117/125000)⟩,
    ⟨areaIndex (0,7,8),true,(102439/250000)⟩,
    ⟨areaIndex (0,4,9),true,(325417/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(326191/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(20077/62500)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 29,[182,
    17,
    142],⟨areaIndex (1,5,9),true,(308219/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[175,
    10,
    137],⟨areaIndex (1,7,8),true,(183357/500000)⟩⟩,
    .regular ⟨.polynomial 25,[155,
    24,
    139],⟨areaIndex (3,6,8),true,(30001/100000)⟩⟩,
    .regular ⟨.polynomial 26,[150,
    35,
    139],⟨areaIndex (4,7,8),true,(150403/500000)⟩⟩,
    .regular ⟨.polynomial 14,[144,
    15,
    140],⟨areaIndex (5,7,8),true,(344047/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[39,
    168,
    11,
    7,
    213],⟨areaIndex (1,4,8),true,(225481/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[40,
    3,
    203,
    8,
    214],⟨areaIndex (1,6,8),true,(120559/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[227,
    11,
    224,
    13,
    211],⟨areaIndex (0,1,8),true,(83429/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,1,8),true,(83429/500000)⟩,
    ⟨areaIndex (1,6,8),true,(120559/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(225481/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(344047/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(150403/500000)⟩,
    ⟨areaIndex (3,6,8),true,(30001/100000)⟩,
    ⟨areaIndex (1,7,8),true,(183357/500000)⟩,
    ⟨areaIndex (1,5,9),true,(308219/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 27,[31,
    163,
    16,
    180,
    179],⟨areaIndex (0,3,7),true,(112533/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    163,
    21,
    170,
    216],⟨areaIndex (4,7,9),true,(28811/250000)⟩⟩,
    .regular ⟨.polynomial 20,[15,
    163,
    205,
    171,
    156],⟨areaIndex (0,3,9),true,(20737/125000)⟩⟩,
    .regular ⟨.polynomial 4,[217,
    15,
    18,
    208,
    213],⟨areaIndex (0,6,7),true,(19999/200000)⟩⟩,
    .regular ⟨.polynomial 33,[204,
    37,
    13,
    184,
    201],⟨areaIndex (2,5,7),true,(1861/20000)⟩⟩,
    .regular ⟨.polynomial 34,[207,
    168,
    15,
    185,
    184],⟨areaIndex (1,3,7),true,(101369/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    12,
    206,
    14,
    194],⟨areaIndex (1,2,8),true,(15291/100000)⟩⟩,
    .regular ⟨.polynomial 35,[206,
    178,
    17,
    179,
    173],⟨areaIndex (1,3,4),true,(56441/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,3,4),true,(56441/250000)⟩,
    ⟨areaIndex (1,2,8),true,(15291/100000)⟩,
    ⟨areaIndex (1,3,7),true,(101369/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(1861/20000)⟩,
    ⟨areaIndex (0,6,7),true,(19999/200000)⟩,
    ⟨areaIndex (0,3,9),true,(20737/125000)⟩,
    ⟨areaIndex (4,7,9),true,(28811/250000)⟩,
    ⟨areaIndex (0,3,7),true,(112533/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 36,[0,
    168,
    202,
    179,
    199],⟨areaIndex (3,4,5),true,(130959/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[16,
    170,
    191,
    174,
    156],⟨areaIndex (1,3,9),true,(24487/200000)⟩⟩,
    .regular ⟨.polynomial 6,[204,
    16,
    12,
    19,
    196],⟨areaIndex (1,4,7),true,(2776/15625)⟩⟩,
    .regular ⟨.polynomial 7,[205,
    15,
    0,
    171,
    202],⟨areaIndex (4,5,7),true,(133093/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[192,
    15,
    7,
    175,
    185],⟨areaIndex (3,5,7),true,(47339/500000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [25,
    186] ⟨areaIndex (0,2,8),true,(237783/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [35,
    229] ⟨areaIndex (0,2,3),true,(2951/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[242,
    208,
    229,
    241,
    12,
    5,
    184],⟨areaIndex (3,6,9),true,(14261/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,6,9),true,(14261/125000)⟩,
    ⟨areaIndex (0,2,3),true,(2951/31250)⟩,
    ⟨areaIndex (0,2,8),true,(237783/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(47339/500000)⟩,
    ⟨areaIndex (4,5,7),true,(133093/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(2776/15625)⟩,
    ⟨areaIndex (1,3,9),true,(24487/200000)⟩,
    ⟨areaIndex (3,4,5),true,(130959/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[238,
    191,
    225,
    237,
    31,
    192,
    4],⟨areaIndex (4,6,7),true,(128701/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[225,
    170,
    13,
    226,
    31,
    177,
    21],⟨areaIndex (4,6,8),true,(140307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[226,
    171,
    14,
    227,
    31,
    177,
    16],⟨areaIndex (4,6,9),true,(139087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[226,
    171,
    224,
    228,
    248,
    218,
    29],⟨areaIndex (1,3,6),true,(28247/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[227,
    172,
    225,
    229,
    245,
    29,
    26],⟨areaIndex (1,6,7),true,(74117/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[228,
    173,
    226,
    230,
    43,
    28,
    203],⟨areaIndex (1,6,9),true,(122241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[228,
    172,
    45,
    231,
    252,
    33,
    40],⟨areaIndex (1,2,6),true,(31747/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[207,
    167,
    205,
    40,
    249,
    19,
    228],⟨areaIndex (0,6,9),true,(46903/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,6,9),true,(46903/500000)⟩,
    ⟨areaIndex (1,2,6),true,(31747/250000)⟩,
    ⟨areaIndex (1,6,9),true,(122241/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(74117/500000)⟩,
    ⟨areaIndex (1,3,6),true,(28247/200000)⟩,
    ⟨areaIndex (4,6,9),true,(139087/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(140307/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(128701/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[194,
    179,
    185,
    193,
    253,
    252,
    24],⟨areaIndex (0,1,9),true,(150463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[195,
    180,
    186,
    194,
    10,
    248,
    11],⟨areaIndex (0,2,9),true,(83473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[196,
    181,
    187,
    195,
    25,
    41,
    38],⟨areaIndex (0,7,9),true,(224409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[197,
    182,
    188,
    196,
    14,
    15,
    30],⟨areaIndex (5,7,9),true,(39579/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[194,
    176,
    189,
    193,
    230,
    39,
    21],⟨areaIndex (1,2,9),true,(137617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[195,
    177,
    190,
    194,
    23,
    38,
    35],⟨areaIndex (1,7,9),true,(90397/500000)⟩⟩,
    .regular ⟨.polynomial 22,[233,
    27,
    191],⟨areaIndex (0,3,8),true,(43987/125000)⟩⟩,
    .regular ⟨.polynomial 8,[245,
    27,
    14],⟨areaIndex (0,4,7),true,(10053/31250)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,7),true,(10053/31250)⟩,
    ⟨areaIndex (0,3,8),true,(43987/125000)⟩,
    ⟨areaIndex (1,7,9),true,(90397/500000)⟩,
    ⟨areaIndex (1,2,9),true,(137617/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(39579/250000)⟩,
    ⟨areaIndex (0,7,9),true,(224409/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(83473/500000)⟩,
    ⟨areaIndex (0,1,9),true,(150463/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 9,[246,
    237,
    14],⟨areaIndex (0,4,8),true,(326307/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[247,
    9,
    14],⟨areaIndex (0,4,9),true,(325893/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[237,
    7,
    178],⟨areaIndex (0,7,8),true,(410409/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[225,
    12,
    210],⟨areaIndex (1,2,5),true,(78247/250000)⟩⟩,
    .regular ⟨.polynomial 37,[226,
    16,
    204],⟨areaIndex (1,3,5),true,(65447/200000)⟩⟩,
    .regular ⟨.polynomial 32,[219,
    27,
    198],⟨areaIndex (1,3,8),true,(61687/200000)⟩⟩,
    .regular ⟨.polynomial 12,[228,
    17,
    191],⟨areaIndex (1,5,7),true,(167117/500000)⟩⟩,
    .regular ⟨.polynomial 24,[229,
    40,
    191],⟨areaIndex (1,5,8),true,(306559/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,5,8),true,(306559/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(167117/500000)⟩,
    ⟨areaIndex (1,3,8),true,(61687/200000)⟩,
    ⟨areaIndex (1,3,5),true,(65447/200000)⟩,
    ⟨areaIndex (1,2,5),true,(78247/250000)⟩,
    ⟨areaIndex (0,7,8),true,(410409/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(325893/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(326307/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 29,[230,
    18,
    190],⟨areaIndex (1,5,9),true,(308241/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[223,
    11,
    185],⟨areaIndex (1,7,8),true,(183397/500000)⟩⟩,
    .regular ⟨.polynomial 25,[203,
    26,
    187],⟨areaIndex (3,6,8),true,(37511/125000)⟩⟩,
    .regular ⟨.polynomial 26,[198,
    41,
    187],⟨areaIndex (4,7,8),true,(75311/250000)⟩⟩,
    .regular ⟨.polynomial 14,[192,
    16,
    188],⟨areaIndex (5,7,8),true,(86079/250000)⟩⟩,
    .regular ⟨.polynomial 16,[45,
    216,
    12,
    7,
    261],⟨areaIndex (1,4,8),true,(45143/200000)⟩⟩,
    .regular ⟨.polynomial 17,[46,
    3,
    251,
    8,
    262],⟨areaIndex (1,6,8),true,(60383/500000)⟩⟩,
    .regular ⟨.polynomial 18,[275,
    12,
    272,
    14,
    259],⟨areaIndex (0,1,8),true,(167081/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,8),true,(167081/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(60383/500000)⟩,
    ⟨areaIndex (1,4,8),true,(45143/200000)⟩,
    ⟨areaIndex (5,7,8),true,(86079/250000)⟩,
    ⟨areaIndex (4,7,8),true,(75311/250000)⟩,
    ⟨areaIndex (3,6,8),true,(37511/125000)⟩,
    ⟨areaIndex (1,7,8),true,(183397/500000)⟩,
    ⟨areaIndex (1,5,9),true,(308241/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 27,[33,
    211,
    17,
    228,
    227],⟨areaIndex (0,3,7),true,(11271/100000)⟩⟩,
    .regular ⟨.polynomial 19,[15,
    211,
    22,
    218,
    264],⟨areaIndex (4,7,9),true,(115481/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[16,
    211,
    253,
    219,
    204],⟨areaIndex (0,3,9),true,(33217/200000)⟩⟩,
    .regular ⟨.polynomial 4,[265,
    16,
    19,
    256,
    261],⟨areaIndex (0,6,7),true,(25037/250000)⟩⟩,
    .regular ⟨.polynomial 33,[252,
    39,
    13,
    232,
    249],⟨areaIndex (2,5,7),true,(9309/100000)⟩⟩,
    .regular ⟨.polynomial 34,[255,
    216,
    15,
    233,
    232],⟨areaIndex (1,3,7),true,(101373/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    12,
    254,
    14,
    242],⟨areaIndex (1,2,8),true,(30599/200000)⟩⟩,
    .regular ⟨.polynomial 30,[14,
    216,
    237,
    220,
    202],⟨areaIndex (1,3,9),true,(122441/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,3,9),true,(122441/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(30599/200000)⟩,
    ⟨areaIndex (1,3,7),true,(101373/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(9309/100000)⟩,
    ⟨areaIndex (0,6,7),true,(25037/250000)⟩,
    ⟨areaIndex (0,3,9),true,(33217/200000)⟩,
    ⟨areaIndex (4,7,9),true,(115481/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(11271/100000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 6,[250,
    14,
    10,
    17,
    242],⟨areaIndex (1,4,7),true,(177777/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[251,
    13,
    0,
    217,
    248],⟨areaIndex (4,5,7),true,(33317/250000)⟩⟩,
    .regular ⟨.polynomial 31,[238,
    13,
    5,
    221,
    231],⟨areaIndex (3,5,7),true,(18949/200000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [24,
    232] ⟨areaIndex (0,2,8),true,(119081/500000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [34,
    275] ⟨areaIndex (0,2,3),true,(94623/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[288,
    254,
    275,
    287,
    10,
    5,
    230],⟨areaIndex (3,6,9),true,(7133/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[284,
    237,
    271,
    283,
    30,
    238,
    4],⟨areaIndex (4,6,7),true,(64393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[271,
    216,
    11,
    272,
    30,
    223,
    19],⟨areaIndex (4,6,8),true,(70183/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,8),true,(70183/500000)⟩,
    ⟨areaIndex (4,6,7),true,(64393/500000)⟩,
    ⟨areaIndex (3,6,9),true,(7133/62500)⟩,
    ⟨areaIndex (0,2,3),true,(94623/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(119081/500000)⟩,
    ⟨areaIndex (3,5,7),true,(18949/200000)⟩,
    ⟨areaIndex (4,5,7),true,(33317/250000)⟩,
    ⟨areaIndex (1,4,7),true,(177777/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[272,
    217,
    12,
    273,
    30,
    223,
    14],⟨areaIndex (4,6,9),true,(34831/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[272,
    217,
    270,
    274,
    294,
    28,
    27],⟨areaIndex (1,3,6),true,(141237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[273,
    218,
    271,
    275,
    291,
    27,
    24],⟨areaIndex (1,6,7),true,(18531/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[274,
    219,
    272,
    276,
    42,
    26,
    249],⟨areaIndex (1,6,9),true,(122253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[274,
    218,
    44,
    277,
    298,
    32,
    39],⟨areaIndex (1,2,6),true,(31753/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[253,
    213,
    251,
    39,
    295,
    17,
    274],⟨areaIndex (0,6,9),true,(1466/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[240,
    225,
    231,
    239,
    299,
    298,
    22],⟨areaIndex (0,1,9),true,(9407/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[241,
    226,
    232,
    240,
    10,
    294,
    11],⟨areaIndex (0,2,9),true,(5223/31250)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,9),true,(5223/31250)⟩,
    ⟨areaIndex (0,1,9),true,(9407/62500)⟩,
    ⟨areaIndex (0,6,9),true,(1466/15625)⟩,
    ⟨areaIndex (1,2,6),true,(31753/250000)⟩,
    ⟨areaIndex (1,6,9),true,(122253/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(18531/125000)⟩,
    ⟨areaIndex (1,3,6),true,(141237/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(34831/250000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[242,
    227,
    233,
    241,
    23,
    40,
    37],⟨areaIndex (0,7,9),true,(44951/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[243,
    228,
    234,
    242,
    14,
    15,
    28],⟨areaIndex (5,7,9),true,(39613/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[240,
    222,
    235,
    239,
    276,
    38,
    19],⟨areaIndex (1,2,9),true,(137639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[241,
    223,
    236,
    240,
    21,
    36,
    33],⟨areaIndex (1,7,9),true,(180817/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[279,
    25,
    237],⟨areaIndex (0,3,8),true,(70417/200000)⟩⟩,
    .regular ⟨.polynomial 8,[291,
    25,
    14],⟨areaIndex (0,4,7),true,(160967/500000)⟩⟩,
    .regular ⟨.polynomial 9,[292,
    283,
    14],⟨areaIndex (0,4,8),true,(163183/500000)⟩⟩,
    .regular ⟨.polynomial 10,[293,
    9,
    14],⟨areaIndex (0,4,9),true,(81537/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,9),true,(81537/250000)⟩,
    ⟨areaIndex (0,4,8),true,(163183/500000)⟩,
    ⟨areaIndex (0,4,7),true,(160967/500000)⟩,
    ⟨areaIndex (0,3,8),true,(70417/200000)⟩,
    ⟨areaIndex (1,7,9),true,(180817/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(137639/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(39613/250000)⟩,
    ⟨areaIndex (0,7,9),true,(44951/200000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 11,[283,
    7,
    224],⟨areaIndex (0,7,8),true,(82151/200000)⟩⟩,
    .regular ⟨.polynomial 23,[271,
    12,
    256],⟨areaIndex (1,2,5),true,(78253/250000)⟩⟩,
    .regular ⟨.polynomial 37,[272,
    16,
    250],⟨areaIndex (1,3,5),true,(327237/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[265,
    27,
    244],⟨areaIndex (1,3,8),true,(308441/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[274,
    17,
    237],⟨areaIndex (1,5,7),true,(41781/125000)⟩⟩,
    .regular ⟨.polynomial 24,[275,
    38,
    237],⟨areaIndex (1,5,8),true,(153383/500000)⟩⟩,
    .regular ⟨.polynomial 29,[276,
    18,
    236],⟨areaIndex (1,5,9),true,(308253/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[269,
    11,
    231],⟨areaIndex (1,7,8),true,(366817/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,7,8),true,(366817/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(308253/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(153383/500000)⟩,
    ⟨areaIndex (1,5,7),true,(41781/125000)⟩,
    ⟨areaIndex (1,3,8),true,(308441/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(327237/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(78253/250000)⟩,
    ⟨areaIndex (0,7,8),true,(82151/200000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 25,[249,
    26,
    233],⟨areaIndex (3,6,8),true,(9379/31250)⟩⟩,
    .regular ⟨.polynomial 26,[244,
    39,
    233],⟨areaIndex (4,7,8),true,(301481/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[238,
    16,
    234],⟨areaIndex (5,7,8),true,(86113/250000)⟩⟩,
    .regular ⟨.polynomial 16,[43,
    262,
    12,
    7,
    307],⟨areaIndex (1,4,8),true,(112921/500000)⟩⟩,
    .regular ⟨.polynomial 17,[44,
    3,
    297,
    8,
    308],⟨areaIndex (1,6,8),true,(1511/12500)⟩⟩,
    .regular ⟨.polynomial 18,[321,
    12,
    318,
    14,
    305],⟨areaIndex (0,1,8),true,(83599/500000)⟩⟩,
    .regular ⟨.polynomial 27,[33,
    257,
    17,
    274,
    273],⟨areaIndex (0,3,7),true,(56403/500000)⟩⟩,
    .regular ⟨.polynomial 19,[15,
    257,
    22,
    264,
    310],⟨areaIndex (4,7,9),true,(115607/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,7,9),true,(115607/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(56403/500000)⟩,
    ⟨areaIndex (0,1,8),true,(83599/500000)⟩,
    ⟨areaIndex (1,6,8),true,(1511/12500)⟩,
    ⟨areaIndex (1,4,8),true,(112921/500000)⟩,
    ⟨areaIndex (5,7,8),true,(86113/250000)⟩,
    ⟨areaIndex (4,7,8),true,(301481/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9379/31250)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 20,[16,
    257,
    299,
    265,
    250],⟨areaIndex (0,3,9),true,(83093/500000)⟩⟩,
    .regular ⟨.polynomial 4,[311,
    16,
    19,
    302,
    307],⟨areaIndex (0,6,7),true,(25057/250000)⟩⟩,
    .regular ⟨.polynomial 33,[298,
    39,
    13,
    278,
    295],⟨areaIndex (2,5,7),true,(93107/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[301,
    262,
    15,
    279,
    278],⟨areaIndex (1,3,7),true,(50687/500000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    12,
    300,
    14,
    288],⟨areaIndex (1,2,8),true,(153033/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[14,
    262,
    283,
    266,
    248],⟨areaIndex (1,3,9),true,(24489/200000)⟩⟩,
    .regular ⟨.polynomial 6,[296,
    14,
    10,
    17,
    288],⟨areaIndex (1,4,7),true,(177829/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[297,
    13,
    0,
    263,
    294],⟨areaIndex (4,5,7),true,(133363/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,5,7),true,(133363/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(177829/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(24489/200000)⟩,
    ⟨areaIndex (1,2,8),true,(153033/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(50687/500000)⟩,
    ⟨areaIndex (2,5,7),true,(93107/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(25057/250000)⟩,
    ⟨areaIndex (0,3,9),true,(83093/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 31,[284,
    13,
    5,
    267,
    277],⟨areaIndex (3,5,7),true,(47389/500000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [24,
    278] ⟨areaIndex (0,2,8),true,(119181/500000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [34,
    321] ⟨areaIndex (0,2,3),true,(94731/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[334,
    300,
    321,
    333,
    10,
    5,
    276],⟨areaIndex (3,6,9),true,(2283/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[330,
    283,
    317,
    329,
    30,
    284,
    4],⟨areaIndex (4,6,7),true,(12883/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[317,
    262,
    11,
    318,
    30,
    269,
    19],⟨areaIndex (4,6,8),true,(70199/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[318,
    263,
    12,
    319,
    30,
    269,
    14],⟨areaIndex (4,6,9),true,(2789/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[318,
    263,
    316,
    320,
    340,
    28,
    27],⟨areaIndex (1,3,6),true,(70619/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,6),true,(70619/500000)⟩,
    ⟨areaIndex (4,6,9),true,(2789/20000)⟩,
    ⟨areaIndex (4,6,8),true,(70199/500000)⟩,
    ⟨areaIndex (4,6,7),true,(12883/100000)⟩,
    ⟨areaIndex (3,6,9),true,(2283/20000)⟩,
    ⟨areaIndex (0,2,3),true,(94731/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(119181/500000)⟩,
    ⟨areaIndex (3,5,7),true,(47389/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[319,
    264,
    317,
    321,
    337,
    27,
    24],⟨areaIndex (1,6,7),true,(37063/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[320,
    265,
    318,
    322,
    42,
    26,
    295],⟨areaIndex (1,6,9),true,(6113/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[320,
    264,
    44,
    323,
    344,
    32,
    39],⟨areaIndex (1,2,6),true,(127023/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[299,
    259,
    297,
    39,
    341,
    17,
    320],⟨areaIndex (0,6,9),true,(93833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[286,
    271,
    277,
    285,
    345,
    344,
    22],⟨areaIndex (0,1,9),true,(75269/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[287,
    272,
    278,
    286,
    10,
    340,
    11],⟨areaIndex (0,2,9),true,(4181/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[288,
    273,
    279,
    287,
    23,
    40,
    37],⟨areaIndex (0,7,9),true,(112469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[289,
    274,
    280,
    288,
    14,
    15,
    28],⟨areaIndex (5,7,9),true,(158521/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,7,9),true,(158521/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(112469/500000)⟩,
    ⟨areaIndex (0,2,9),true,(4181/25000)⟩,
    ⟨areaIndex (0,1,9),true,(75269/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93833/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127023/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(6113/50000)⟩,
    ⟨areaIndex (1,6,7),true,(37063/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[286,
    268,
    281,
    285,
    322,
    38,
    19],⟨areaIndex (1,2,9),true,(137649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[287,
    269,
    282,
    286,
    21,
    36,
    33],⟨areaIndex (1,7,9),true,(22603/125000)⟩⟩,
    .regular ⟨.polynomial 22,[325,
    25,
    283],⟨areaIndex (0,3,8),true,(176093/500000)⟩⟩,
    .regular ⟨.polynomial 8,[337,
    25,
    14],⟨areaIndex (0,4,7),true,(161029/500000)⟩⟩,
    .regular ⟨.polynomial 9,[338,
    329,
    14],⟨areaIndex (0,4,8),true,(163199/500000)⟩⟩,
    .regular ⟨.polynomial 10,[339,
    9,
    14],⟨areaIndex (0,4,9),true,(326283/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[329,
    7,
    270],⟨areaIndex (0,7,8),true,(205469/500000)⟩⟩,
    .regular ⟨.polynomial 23,[317,
    12,
    302],⟨areaIndex (1,2,5),true,(313023/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,2,5),true,(313023/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(205469/500000)⟩,
    ⟨areaIndex (0,4,9),true,(326283/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(163199/500000)⟩,
    ⟨areaIndex (0,4,7),true,(161029/500000)⟩,
    ⟨areaIndex (0,3,8),true,(176093/500000)⟩,
    ⟨areaIndex (1,7,9),true,(22603/125000)⟩,
    ⟨areaIndex (1,2,9),true,(137649/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 37,[318,
    16,
    296],⟨areaIndex (1,3,5),true,(163619/500000)⟩⟩,
    .regular ⟨.polynomial 32,[311,
    27,
    290],⟨areaIndex (1,3,8),true,(61689/200000)⟩⟩,
    .regular ⟨.polynomial 12,[320,
    17,
    283],⟨areaIndex (1,5,7),true,(83563/250000)⟩⟩,
    .regular ⟨.polynomial 24,[321,
    38,
    283],⟨areaIndex (1,5,8),true,(959/3125)⟩⟩,
    .regular ⟨.polynomial 29,[322,
    18,
    282],⟨areaIndex (1,5,9),true,(15413/50000)⟩⟩,
    .regular ⟨.polynomial 13,[315,
    11,
    277],⟨areaIndex (1,7,8),true,(45853/125000)⟩⟩,
    .regular ⟨.polynomial 25,[295,
    26,
    279],⟨areaIndex (3,6,8),true,(6003/20000)⟩⟩,
    .regular ⟨.polynomial 26,[290,
    39,
    279],⟨areaIndex (4,7,8),true,(301607/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,7,8),true,(301607/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(6003/20000)⟩,
    ⟨areaIndex (1,7,8),true,(45853/125000)⟩,
    ⟨areaIndex (1,5,9),true,(15413/50000)⟩,
    ⟨areaIndex (1,5,8),true,(959/3125)⟩,
    ⟨areaIndex (1,5,7),true,(83563/250000)⟩,
    ⟨areaIndex (1,3,8),true,(61689/200000)⟩,
    ⟨areaIndex (1,3,5),true,(163619/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 14,[284,
    16,
    280],⟨areaIndex (5,7,8),true,(344521/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[43,
    308,
    12,
    7,
    353],⟨areaIndex (1,4,8),true,(225909/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[44,
    3,
    343,
    8,
    354],⟨areaIndex (1,6,8),true,(6047/50000)⟩⟩,
    .regular ⟨.polynomial 18,[367,
    12,
    364,
    14,
    351],⟨areaIndex (0,1,8),true,(167261/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[33,
    303,
    17,
    320,
    319],⟨areaIndex (0,3,7),true,(56429/500000)⟩⟩,
    .regular ⟨.polynomial 19,[15,
    303,
    22,
    310,
    356],⟨areaIndex (4,7,9),true,(57837/500000)⟩⟩,
    .regular ⟨.polynomial 20,[16,
    303,
    345,
    311,
    296],⟨areaIndex (0,3,9),true,(1039/6250)⟩⟩,
    .regular ⟨.polynomial 4,[357,
    16,
    19,
    348,
    353],⟨areaIndex (0,6,7),true,(10027/100000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,6,7),true,(10027/100000)⟩,
    ⟨areaIndex (0,3,9),true,(1039/6250)⟩,
    ⟨areaIndex (4,7,9),true,(57837/500000)⟩,
    ⟨areaIndex (0,3,7),true,(56429/500000)⟩,
    ⟨areaIndex (0,1,8),true,(167261/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(6047/50000)⟩,
    ⟨areaIndex (1,4,8),true,(225909/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(344521/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 33,[344,
    39,
    13,
    324,
    341],⟨areaIndex (2,5,7),true,(18623/200000)⟩⟩,
    .regular ⟨.polynomial 34,[347,
    308,
    15,
    325,
    324],⟨areaIndex (1,3,7),true,(811/8000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    12,
    346,
    14,
    334],⟨areaIndex (1,2,8),true,(153051/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[18,
    318,
    17,
    138,
    313],⟨areaIndex (1,3,4),true,(56443/250000)⟩⟩,
    .regular ⟨.polynomial 36,[0,
    308,
    342,
    319,
    339],⟨areaIndex (3,4,5),true,(1637/12500)⟩⟩,
    .regular ⟨.polynomial 30,[16,
    310,
    331,
    314,
    296],⟨areaIndex (1,3,9),true,(122447/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[344,
    16,
    12,
    19,
    336],⟨areaIndex (1,4,7),true,(88927/500000)⟩⟩,
    .regular ⟨.polynomial 7,[345,
    15,
    0,
    311,
    342],⟨areaIndex (4,5,7),true,(33353/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,5,7),true,(33353/250000)⟩,
    ⟨areaIndex (1,4,7),true,(88927/500000)⟩,
    ⟨areaIndex (1,3,9),true,(122447/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(1637/12500)⟩,
    ⟨areaIndex (1,3,4),true,(56443/250000)⟩,
    ⟨areaIndex (1,2,8),true,(153051/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(811/8000)⟩,
    ⟨areaIndex (2,5,7),true,(18623/200000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 31,[332,
    15,
    7,
    315,
    325],⟨areaIndex (3,5,7),true,(18959/200000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [26,
    326] ⟨areaIndex (0,2,8),true,(238469/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [36,
    369] ⟨areaIndex (0,2,3),true,(9479/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[382,
    348,
    369,
    381,
    12,
    5,
    324],⟨areaIndex (3,6,9),true,(114161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[378,
    331,
    365,
    377,
    32,
    332,
    4],⟨areaIndex (4,6,7),true,(128853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[365,
    310,
    13,
    366,
    32,
    317,
    21],⟨areaIndex (4,6,8),true,(28083/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[366,
    311,
    14,
    367,
    32,
    317,
    16],⟨areaIndex (4,6,9),true,(139517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[366,
    311,
    364,
    368,
    384,
    28,
    25],⟨areaIndex (1,6,7),true,(148253/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,6,7),true,(148253/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(139517/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(28083/200000)⟩,
    ⟨areaIndex (4,6,7),true,(128853/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(114161/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(9479/100000)⟩,
    ⟨areaIndex (0,2,8),true,(238469/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(18959/200000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[367,
    312,
    365,
    369,
    43,
    27,
    342],⟨areaIndex (1,6,9),true,(122263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[367,
    311,
    45,
    370,
    391,
    33,
    40],⟨areaIndex (1,2,6),true,(127029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[346,
    306,
    344,
    40,
    388,
    18,
    367],⟨areaIndex (0,6,9),true,(46919/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[333,
    318,
    324,
    332,
    392,
    391,
    23],⟨areaIndex (0,1,9),true,(18819/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[334,
    319,
    325,
    333,
    9,
    387,
    10],⟨areaIndex (0,2,9),true,(167297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[335,
    320,
    326,
    334,
    24,
    41,
    38],⟨areaIndex (0,7,9),true,(112517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[336,
    321,
    327,
    335,
    13,
    14,
    29],⟨areaIndex (5,7,9),true,(158557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[333,
    315,
    328,
    332,
    369,
    39,
    20],⟨areaIndex (1,2,9),true,(68827/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,2,9),true,(68827/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158557/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(112517/500000)⟩,
    ⟨areaIndex (0,2,9),true,(167297/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(18819/125000)⟩,
    ⟨areaIndex (0,6,9),true,(46919/500000)⟩,
    ⟨areaIndex (1,2,6),true,(127029/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(122263/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[334,
    316,
    329,
    333,
    22,
    37,
    34],⟨areaIndex (1,7,9),true,(90413/500000)⟩⟩,
    .regular ⟨.polynomial 22,[372,
    26,
    330],⟨areaIndex (0,3,8),true,(4403/12500)⟩⟩,
    .regular ⟨.polynomial 8,[384,
    26,
    13],⟨areaIndex (0,4,7),true,(322123/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[385,
    376,
    13],⟨areaIndex (0,4,8),true,(65283/200000)⟩⟩,
    .regular ⟨.polynomial 10,[386,
    9,
    13],⟨areaIndex (0,4,9),true,(65271/200000)⟩⟩,
    .regular ⟨.polynomial 11,[376,
    7,
    317],⟨areaIndex (0,7,8),true,(205517/500000)⟩⟩,
    .regular ⟨.polynomial 23,[364,
    12,
    349],⟨areaIndex (1,2,5),true,(313029/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[357,
    25,
    336],⟨areaIndex (1,3,8),true,(308447/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,3,8),true,(308447/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(313029/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(205517/500000)⟩,
    ⟨areaIndex (0,4,9),true,(65271/200000)⟩,
    ⟨areaIndex (0,4,8),true,(65283/200000)⟩,
    ⟨areaIndex (0,4,7),true,(322123/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(4403/12500)⟩,
    ⟨areaIndex (1,7,9),true,(90413/500000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 12,[366,
    16,
    329],⟨areaIndex (1,5,7),true,(334253/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[367,
    38,
    329],⟨areaIndex (1,5,8),true,(15347/50000)⟩⟩,
    .regular ⟨.polynomial 29,[368,
    17,
    328],⟨areaIndex (1,5,9),true,(308263/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[361,
    10,
    323],⟨areaIndex (1,7,8),true,(183413/500000)⟩⟩,
    .regular ⟨.polynomial 25,[341,
    24,
    325],⟨areaIndex (3,6,8),true,(300161/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[336,
    39,
    325],⟨areaIndex (4,7,8),true,(150837/500000)⟩⟩,
    .regular ⟨.polynomial 14,[330,
    15,
    326],⟨areaIndex (5,7,8),true,(344557/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[43,
    354,
    11,
    7,
    399],⟨areaIndex (1,4,8),true,(45189/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,4,8),true,(45189/200000)⟩,
    ⟨areaIndex (5,7,8),true,(344557/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(150837/500000)⟩,
    ⟨areaIndex (3,6,8),true,(300161/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(183413/500000)⟩,
    ⟨areaIndex (1,5,9),true,(308263/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(15347/50000)⟩,
    ⟨areaIndex (1,5,7),true,(334253/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 17,[44,
    3,
    389,
    8,
    400],⟨areaIndex (1,6,8),true,(30243/250000)⟩⟩,
    .regular ⟨.polynomial 18,[413,
    11,
    410,
    13,
    397],⟨areaIndex (0,1,8),true,(167293/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[31,
    349,
    16,
    366,
    365],⟨areaIndex (0,3,7),true,(112887/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    349,
    21,
    356,
    402],⟨areaIndex (4,7,9),true,(115709/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[15,
    349,
    391,
    357,
    342],⟨areaIndex (0,3,9),true,(41567/250000)⟩⟩,
    .regular ⟨.polynomial 4,[403,
    15,
    18,
    394,
    399],⟨areaIndex (0,6,7),true,(25073/250000)⟩⟩,
    .regular ⟨.polynomial 33,[390,
    37,
    13,
    370,
    387],⟨areaIndex (2,5,7),true,(93119/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[393,
    354,
    15,
    371,
    370],⟨areaIndex (1,3,7),true,(1584/15625)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,3,7),true,(1584/15625)⟩,
    ⟨areaIndex (2,5,7),true,(93119/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(25073/250000)⟩,
    ⟨areaIndex (0,3,9),true,(41567/250000)⟩,
    ⟨areaIndex (4,7,9),true,(115709/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(112887/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(167293/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(30243/250000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 5,[17,
    12,
    392,
    14,
    380],⟨areaIndex (1,2,8),true,(7653/50000)⟩⟩,
    .regular ⟨.polynomial 30,[14,
    354,
    375,
    358,
    340],⟨areaIndex (1,3,9),true,(7653/62500)⟩⟩,
    .regular ⟨.polynomial 6,[388,
    14,
    10,
    17,
    380],⟨areaIndex (1,4,7),true,(177867/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[389,
    13,
    0,
    355,
    386],⟨areaIndex (4,5,7),true,(133439/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[376,
    13,
    5,
    359,
    369],⟨areaIndex (3,5,7),true,(94803/1000000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [23,
    370] ⟨areaIndex (0,2,8),true,(59631/250000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [33,
    413] ⟨areaIndex (0,2,3),true,(47411/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[426,
    392,
    413,
    425,
    10,
    5,
    368],⟨areaIndex (3,6,9),true,(114167/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,9),true,(114167/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(47411/500000)⟩,
    ⟨areaIndex (0,2,8),true,(59631/250000)⟩,
    ⟨areaIndex (3,5,7),true,(94803/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(133439/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(177867/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(7653/62500)⟩,
    ⟨areaIndex (1,2,8),true,(7653/50000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[422,
    375,
    409,
    421,
    29,
    376,
    4],⟨areaIndex (4,6,7),true,(25773/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[409,
    354,
    11,
    410,
    29,
    361,
    19],⟨areaIndex (4,6,8),true,(17553/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[410,
    355,
    12,
    411,
    29,
    361,
    14],⟨areaIndex (4,6,9),true,(139553/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[410,
    355,
    408,
    412,
    432,
    74,
    27],⟨areaIndex (1,3,6),true,(141239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[411,
    356,
    409,
    413,
    429,
    27,
    24],⟨areaIndex (1,6,7),true,(74127/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[412,
    357,
    410,
    414,
    41,
    26,
    387],⟨areaIndex (1,6,9),true,(24453/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[412,
    356,
    43,
    415,
    436,
    31,
    38],⟨areaIndex (1,2,6),true,(127031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[391,
    351,
    389,
    38,
    433,
    17,
    412],⟨areaIndex (0,6,9),true,(93841/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,6,9),true,(93841/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127031/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(24453/200000)⟩,
    ⟨areaIndex (1,6,7),true,(74127/500000)⟩,
    ⟨areaIndex (1,3,6),true,(141239/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(139553/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(17553/125000)⟩,
    ⟨areaIndex (4,6,7),true,(25773/200000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[378,
    363,
    369,
    377,
    437,
    436,
    22],⟨areaIndex (0,1,9),true,(150559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[379,
    364,
    370,
    378,
    10,
    432,
    11],⟨areaIndex (0,2,9),true,(167327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[380,
    365,
    371,
    379,
    23,
    39,
    36],⟨areaIndex (0,7,9),true,(112543/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[381,
    366,
    372,
    380,
    14,
    15,
    28],⟨areaIndex (5,7,9),true,(6343/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[378,
    360,
    373,
    377,
    414,
    37,
    19],⟨areaIndex (1,2,9),true,(17207/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[379,
    361,
    374,
    378,
    21,
    36,
    33],⟨areaIndex (1,7,9),true,(45207/250000)⟩⟩,
    .regular ⟨.polynomial 22,[417,
    25,
    375],⟨areaIndex (0,3,8),true,(88067/250000)⟩⟩,
    .regular ⟨.polynomial 8,[429,
    25,
    14],⟨areaIndex (0,4,7),true,(322157/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,4,7),true,(322157/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(88067/250000)⟩,
    ⟨areaIndex (1,7,9),true,(45207/250000)⟩,
    ⟨areaIndex (1,2,9),true,(17207/125000)⟩,
    ⟨areaIndex (5,7,9),true,(6343/40000)⟩,
    ⟨areaIndex (0,7,9),true,(112543/500000)⟩,
    ⟨areaIndex (0,2,9),true,(167327/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(150559/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 9,[430,
    421,
    14],⟨areaIndex (0,4,8),true,(40803/125000)⟩⟩,
    .regular ⟨.polynomial 10,[431,
    9,
    14],⟨areaIndex (0,4,9),true,(163197/500000)⟩⟩,
    .regular ⟨.polynomial 11,[421,
    7,
    362],⟨areaIndex (0,7,8),true,(205543/500000)⟩⟩,
    .regular ⟨.polynomial 23,[409,
    12,
    394],⟨areaIndex (1,2,5),true,(313031/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[410,
    16,
    388],⟨areaIndex (1,3,5),true,(327239/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[403,
    27,
    382],⟨areaIndex (1,3,8),true,(9639/31250)⟩⟩,
    .regular ⟨.polynomial 12,[412,
    17,
    375],⟨areaIndex (1,5,7),true,(167127/500000)⟩⟩,
    .regular ⟨.polynomial 24,[413,
    38,
    375],⟨areaIndex (1,5,8),true,(76743/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,5,8),true,(76743/250000)⟩,
    ⟨areaIndex (1,5,7),true,(167127/500000)⟩,
    ⟨areaIndex (1,3,8),true,(9639/31250)⟩,
    ⟨areaIndex (1,3,5),true,(327239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(313031/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(205543/500000)⟩,
    ⟨areaIndex (0,4,9),true,(163197/500000)⟩,
    ⟨areaIndex (0,4,8),true,(40803/125000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 29,[414,
    18,
    374],⟨areaIndex (1,5,9),true,(61653/200000)⟩⟩,
    .regular ⟨.polynomial 13,[407,
    11,
    369],⟨areaIndex (1,7,8),true,(91707/250000)⟩⟩,
    .regular ⟨.polynomial 25,[387,
    26,
    371],⟨areaIndex (3,6,8),true,(300167/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[382,
    39,
    371],⟨areaIndex (4,7,8),true,(301709/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[376,
    16,
    372],⟨areaIndex (5,7,8),true,(13783/40000)⟩⟩,
    .regular ⟨.polynomial 16,[43,
    400,
    12,
    7,
    445],⟨areaIndex (1,4,8),true,(225963/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[44,
    3,
    435,
    8,
    446],⟨areaIndex (1,6,8),true,(120989/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[459,
    12,
    456,
    14,
    443],⟨areaIndex (0,1,8),true,(167311/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,1,8),true,(167311/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(120989/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(225963/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(13783/40000)⟩,
    ⟨areaIndex (4,7,8),true,(301709/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(300167/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(91707/250000)⟩,
    ⟨areaIndex (1,5,9),true,(61653/200000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 27,[33,
    395,
    17,
    412,
    411],⟨areaIndex (0,3,7),true,(56451/500000)⟩⟩,
    .regular ⟨.polynomial 19,[15,
    395,
    22,
    402,
    448],⟨areaIndex (4,7,9),true,(7233/62500)⟩⟩,
    .regular ⟨.polynomial 20,[16,
    395,
    437,
    403,
    388],⟨areaIndex (0,3,9),true,(41571/250000)⟩⟩,
    .regular ⟨.polynomial 4,[449,
    16,
    19,
    440,
    445],⟨areaIndex (0,6,7),true,(6269/62500)⟩⟩,
    .regular ⟨.polynomial 33,[436,
    39,
    13,
    416,
    433],⟨areaIndex (2,5,7),true,(93121/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    11,
    437,
    13,
    425],⟨areaIndex (1,2,8),true,(19133/125000)⟩⟩,
    .regular ⟨.polynomial 30,[13,
    399,
    420,
    403,
    385],⟨areaIndex (1,3,9),true,(122449/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[433,
    13,
    9,
    16,
    425],⟨areaIndex (1,4,7),true,(88937/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (1,4,7),true,(88937/500000)⟩,
    ⟨areaIndex (1,3,9),true,(122449/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(19133/125000)⟩,
    ⟨areaIndex (2,5,7),true,(93121/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(6269/62500)⟩,
    ⟨areaIndex (0,3,9),true,(41571/250000)⟩,
    ⟨areaIndex (4,7,9),true,(7233/62500)⟩,
    ⟨areaIndex (0,3,7),true,(56451/500000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 7,[434,
    12,
    0,
    400,
    431],⟨areaIndex (4,5,7),true,(33363/250000)⟩⟩,
    .regular ⟨.polynomial 31,[421,
    12,
    4,
    404,
    414],⟨areaIndex (3,5,7),true,(11851/125000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [23,
    415] ⟨areaIndex (0,2,8),true,(119277/500000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [33,
    458] ⟨areaIndex (0,2,3),true,(94839/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[466,
    419,
    453,
    465,
    28,
    420,
    3],⟨areaIndex (4,6,7),true,(16109/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[453,
    398,
    9,
    454,
    28,
    405,
    17],⟨areaIndex (4,6,8),true,(35107/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[454,
    399,
    10,
    455,
    28,
    405,
    12],⟨areaIndex (4,6,9),true,(34893/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[454,
    399,
    452,
    456,
    38,
    22,
    429],⟨areaIndex (1,6,9),true,(61133/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,6,9),true,(61133/500000)⟩,
    ⟨areaIndex (4,6,9),true,(34893/250000)⟩,
    ⟨areaIndex (4,6,8),true,(35107/250000)⟩,
    ⟨areaIndex (4,6,7),true,(16109/125000)⟩,
    ⟨areaIndex (0,2,3),true,(94839/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(119277/500000)⟩,
    ⟨areaIndex (3,5,7),true,(11851/125000)⟩,
    ⟨areaIndex (4,5,7),true,(33363/250000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[454,
    398,
    40,
    457,
    478,
    28,
    35],⟨areaIndex (1,2,6),true,(127033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[433,
    393,
    431,
    35,
    475,
    13,
    454],⟨areaIndex (0,6,9),true,(46921/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[420,
    405,
    411,
    419,
    479,
    478,
    18],⟨areaIndex (0,1,9),true,(150563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[421,
    406,
    412,
    420,
    7,
    474,
    8],⟨areaIndex (0,2,9),true,(167343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[422,
    407,
    413,
    421,
    19,
    36,
    33],⟨areaIndex (0,7,9),true,(112557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[423,
    408,
    414,
    422,
    11,
    12,
    24],⟨areaIndex (5,7,9),true,(31717/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[420,
    402,
    415,
    419,
    456,
    34,
    16],⟨areaIndex (1,2,9),true,(137657/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[458,
    20,
    416],⟨areaIndex (0,3,8),true,(88071/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,8),true,(88071/250000)⟩,
    ⟨areaIndex (1,2,9),true,(137657/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(31717/200000)⟩,
    ⟨areaIndex (0,7,9),true,(112557/500000)⟩,
    ⟨areaIndex (0,2,9),true,(167343/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(150563/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(46921/500000)⟩,
    ⟨areaIndex (1,2,6),true,(127033/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 8,[470,
    20,
    11],⟨areaIndex (0,4,7),true,(5034/15625)⟩⟩,
    .regular ⟨.polynomial 9,[471,
    462,
    11],⟨areaIndex (0,4,8),true,(81607/250000)⟩⟩,
    .regular ⟨.polynomial 10,[472,
    8,
    11],⟨areaIndex (0,4,9),true,(163207/500000)⟩⟩,
    .regular ⟨.polynomial 11,[462,
    6,
    403],⟨areaIndex (0,7,8),true,(205557/500000)⟩⟩,
    .regular ⟨.polynomial 23,[450,
    11,
    435],⟨areaIndex (1,2,5),true,(313033/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[443,
    22,
    422],⟨areaIndex (1,3,8),true,(308449/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[452,
    31,
    414],⟨areaIndex (1,5,8),true,(306989/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[453,
    15,
    413],⟨areaIndex (1,5,9),true,(154133/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,5,9),true,(154133/500000)⟩,
    ⟨areaIndex (1,5,8),true,(306989/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(308449/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(313033/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(205557/500000)⟩,
    ⟨areaIndex (0,4,9),true,(163207/500000)⟩,
    ⟨areaIndex (0,4,8),true,(81607/250000)⟩,
    ⟨areaIndex (0,4,7),true,(5034/15625)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 26,[419,
    30,
    408],⟨areaIndex (4,7,8),true,(9429/31250)⟩⟩,
    .regular ⟨.polynomial 14,[413,
    11,
    409],⟨areaIndex (5,7,8),true,(68917/200000)⟩⟩,
    .regular ⟨.polynomial 16,[34,
    437,
    8,
    4,
    482],⟨areaIndex (1,4,8),true,(225973/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[495,
    7,
    492,
    9,
    479],⟨areaIndex (0,1,8),true,(167321/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[24,
    431,
    12,
    448,
    447],⟨areaIndex (0,3,7),true,(11291/100000)⟩⟩,
    .regular ⟨.polynomial 19,[10,
    431,
    16,
    438,
    484],⟨areaIndex (4,7,9),true,(57869/500000)⟩⟩,
    .regular ⟨.polynomial 20,[11,
    431,
    473,
    439,
    424],⟨areaIndex (0,3,9),true,(41573/250000)⟩⟩,
    .regular ⟨.polynomial 4,[485,
    11,
    14,
    476,
    481],⟨areaIndex (0,6,7),true,(10031/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,6,7),true,(10031/100000)⟩,
    ⟨areaIndex (0,3,9),true,(41573/250000)⟩,
    ⟨areaIndex (4,7,9),true,(57869/500000)⟩,
    ⟨areaIndex (0,3,7),true,(11291/100000)⟩,
    ⟨areaIndex (0,1,8),true,(167321/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(225973/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(68917/200000)⟩,
    ⟨areaIndex (4,7,8),true,(9429/31250)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 33,[472,
    30,
    49,
    452,
    469],⟨areaIndex (2,5,7),true,(46561/500000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    47,
    473,
    10,
    461],⟨areaIndex (1,2,8),true,(153067/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[468,
    48,
    7,
    51,
    460],⟨areaIndex (1,4,7),true,(177877/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[469,
    10,
    0,
    435,
    466],⟨areaIndex (4,5,7),true,(6673/50000)⟩⟩,
    .regular ⟨.polynomial 31,[456,
    10,
    3,
    439,
    449],⟨areaIndex (3,5,7),true,(9481/100000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [17,
    450] ⟨areaIndex (0,2,8),true,(238571/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [26,
    493] ⟨areaIndex (0,2,3),true,(1482/15625)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[501,
    454,
    488,
    500,
    22,
    455,
    3],⟨areaIndex (4,6,7),true,(1031/8000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,6,7),true,(1031/8000)⟩,
    ⟨areaIndex (0,2,3),true,(1482/15625)⟩,
    ⟨areaIndex (0,2,8),true,(238571/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(9481/100000)⟩,
    ⟨areaIndex (4,5,7),true,(6673/50000)⟩,
    ⟨areaIndex (1,4,7),true,(177877/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(153067/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(46561/500000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[488,
    433,
    8,
    489,
    22,
    440,
    15],⟨areaIndex (4,6,8),true,(140431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[489,
    434,
    9,
    490,
    22,
    440,
    11],⟨areaIndex (4,6,9),true,(69791/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[489,
    434,
    487,
    491,
    31,
    18,
    464],⟨areaIndex (1,6,9),true,(122267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[489,
    433,
    33,
    492,
    513,
    22,
    28],⟨areaIndex (1,2,6),true,(63517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[468,
    428,
    466,
    70,
    510,
    12,
    489],⟨areaIndex (0,6,9),true,(93843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[455,
    440,
    446,
    454,
    6,
    508,
    7],⟨areaIndex (0,2,9),true,(20919/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[456,
    441,
    447,
    455,
    17,
    29,
    26],⟨areaIndex (0,7,9),true,(28141/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[457,
    442,
    448,
    456,
    10,
    11,
    21],⟨areaIndex (5,7,9),true,(15859/100000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (5,7,9),true,(15859/100000)⟩,
    ⟨areaIndex (0,7,9),true,(28141/125000)⟩,
    ⟨areaIndex (0,2,9),true,(20919/125000)⟩,
    ⟨areaIndex (0,6,9),true,(93843/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(63517/500000)⟩,
    ⟨areaIndex (1,6,9),true,(122267/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(69791/500000)⟩,
    ⟨areaIndex (4,6,8),true,(140431/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[454,
    436,
    449,
    453,
    490,
    27,
    14],⟨areaIndex (1,2,9),true,(68829/500000)⟩⟩,
    .regular ⟨.polynomial 22,[492,
    18,
    450],⟨areaIndex (0,3,8),true,(88073/250000)⟩⟩,
    .regular ⟨.polynomial 8,[504,
    18,
    10],⟨areaIndex (0,4,7),true,(64437/200000)⟩⟩,
    .regular ⟨.polynomial 9,[505,
    496,
    10],⟨areaIndex (0,4,8),true,(326431/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[506,
    7,
    10],⟨areaIndex (0,4,9),true,(13057/40000)⟩⟩,
    .regular ⟨.polynomial 11,[496,
    6,
    437],⟨areaIndex (0,7,8),true,(51391/125000)⟩⟩,
    .regular ⟨.polynomial 23,[484,
    10,
    469],⟨areaIndex (1,2,5),true,(156517/500000)⟩⟩,
    .regular ⟨.polynomial 29,[485,
    12,
    445],⟨areaIndex (1,5,9),true,(308267/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,5,9),true,(308267/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(156517/500000)⟩,
    ⟨areaIndex (0,7,8),true,(51391/125000)⟩,
    ⟨areaIndex (0,4,9),true,(13057/40000)⟩,
    ⟨areaIndex (0,4,8),true,(326431/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(64437/200000)⟩,
    ⟨areaIndex (0,3,8),true,(88073/250000)⟩,
    ⟨areaIndex (1,2,9),true,(68829/500000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 26,[451,
    26,
    440],⟨areaIndex (4,7,8),true,(150869/500000)⟩⟩,
    .regular ⟨.polynomial 14,[445,
    9,
    441],⟨areaIndex (5,7,8),true,(34459/100000)⟩⟩,
    .regular ⟨.polynomial 16,[30,
    469,
    6,
    36,
    514],⟨areaIndex (1,4,8),true,(225979/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[527,
    5,
    524,
    7,
    511],⟨areaIndex (0,1,8),true,(6693/40000)⟩⟩,
    .regular ⟨.polynomial 27,[21,
    463,
    10,
    480,
    479],⟨areaIndex (0,3,7),true,(22583/200000)⟩⟩,
    .regular ⟨.polynomial 19,[8,
    463,
    14,
    470,
    516],⟨areaIndex (4,7,9),true,(115743/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    463,
    505,
    471,
    456],⟨areaIndex (0,3,9),true,(20787/125000)⟩⟩,
    .regular ⟨.polynomial 4,[517,
    9,
    12,
    508,
    513],⟨areaIndex (0,6,7),true,(100313/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,6,7),true,(100313/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(20787/125000)⟩,
    ⟨areaIndex (4,7,9),true,(115743/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(22583/200000)⟩,
    ⟨areaIndex (0,1,8),true,(6693/40000)⟩,
    ⟨areaIndex (1,4,8),true,(225979/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(34459/100000)⟩,
    ⟨areaIndex (4,7,8),true,(150869/500000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 33,[504,
    27,
    81,
    484,
    501],⟨areaIndex (2,5,7),true,(93123/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[499,
    79,
    6,
    82,
    491],⟨areaIndex (1,4,7),true,(177879/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[500,
    9,
    0,
    466,
    497],⟨areaIndex (4,5,7),true,(16683/125000)⟩⟩,
    .regular ⟨.polynomial 31,[487,
    9,
    2,
    470,
    480],⟨areaIndex (3,5,7),true,(94811/1000000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [14,
    481] ⟨areaIndex (0,2,8),true,(238579/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [23,
    524] ⟨areaIndex (0,2,3),true,(94853/1000000)⟩,
    .support 38 ⟨areaIndex (5,7,8),areaIndex (2,7,8),areaIndex (2,5,8),(1023/1000)⟩ [12,
    483] ⟨areaIndex (2,5,8),true,(199967/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[533,
    486,
    520,
    532,
    20,
    487,
    4],⟨areaIndex (4,6,7),true,(128877/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,6,7),true,(128877/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(199967/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(94853/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(238579/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(94811/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(16683/125000)⟩,
    ⟨areaIndex (1,4,7),true,(177879/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(93123/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[520,
    465,
    8,
    521,
    20,
    472,
    15],⟨areaIndex (4,6,8),true,(8777/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[521,
    466,
    9,
    522,
    20,
    472,
    11],⟨areaIndex (4,6,9),true,(139587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[484,
    469,
    475,
    483,
    4,
    537,
    5],⟨areaIndex (0,2,9),true,(41839/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[485,
    470,
    476,
    484,
    14,
    24,
    21],⟨areaIndex (0,7,9),true,(14071/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[486,
    471,
    477,
    485,
    497,
    493,
    5],⟨areaIndex (2,5,9),true,(58327/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[487,
    472,
    478,
    486,
    9,
    10,
    19],⟨areaIndex (5,7,9),true,(158593/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[521,
    15,
    479],⟨areaIndex (0,3,8),true,(44037/125000)⟩⟩,
    .regular ⟨.polynomial 8,[533,
    15,
    7],⟨areaIndex (0,4,7),true,(32219/100000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,7),true,(32219/100000)⟩,
    ⟨areaIndex (0,3,8),true,(44037/125000)⟩,
    ⟨areaIndex (5,7,9),true,(158593/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(58327/500000)⟩,
    ⟨areaIndex (0,7,9),true,(14071/62500)⟩,
    ⟨areaIndex (0,2,9),true,(41839/250000)⟩,
    ⟨areaIndex (4,6,9),true,(139587/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(8777/62500)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 9,[534,
    525,
    7],⟨areaIndex (0,4,8),true,(10201/31250)⟩⟩,
    .regular ⟨.polynomial 10,[535,
    36,
    7],⟨areaIndex (0,4,9),true,(32643/100000)⟩⟩,
    .regular ⟨.polynomial 11,[525,
    6,
    466],⟨areaIndex (0,7,8),true,(6424/15625)⟩⟩,
    .regular ⟨.polynomial 26,[478,
    21,
    467],⟨areaIndex (4,7,8),true,(301743/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[472,
    6,
    468],⟨areaIndex (5,7,8),true,(344593/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    496,
    4,
    63,
    541],⟨areaIndex (1,4,8),true,(225981/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[16,
    489,
    7,
    506,
    505],⟨areaIndex (0,3,7),true,(112917/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    489,
    11,
    496,
    542],⟨areaIndex (4,7,9),true,(57873/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (4,7,9),true,(57873/500000)⟩,
    ⟨areaIndex (0,3,7),true,(112917/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(225981/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(344593/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(301743/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(6424/15625)⟩,
    ⟨areaIndex (0,4,9),true,(32643/100000)⟩,
    ⟨areaIndex (0,4,8),true,(10201/31250)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 20,[6,
    489,
    531,
    497,
    482],⟨areaIndex (0,3,9),true,(83149/500000)⟩⟩,
    .regular ⟨.polynomial 4,[543,
    6,
    9,
    534,
    539],⟨areaIndex (0,6,7),true,(20063/200000)⟩⟩,
    .regular ⟨.polynomial 6,[524,
    104,
    4,
    107,
    516],⟨areaIndex (1,4,7),true,(4447/25000)⟩⟩,
    .regular ⟨.polynomial 7,[525,
    7,
    0,
    491,
    522],⟨areaIndex (4,5,7),true,(66733/500000)⟩⟩,
    .regular ⟨.polynomial 31,[512,
    7,
    27,
    495,
    505],⟨areaIndex (3,5,7),true,(23703/250000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [10,
    506] ⟨areaIndex (0,2,8),true,(238583/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    549] ⟨areaIndex (0,2,3),true,(11857/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[557,
    510,
    544,
    556,
    15,
    511,
    3],⟨areaIndex (4,6,7),true,(64439/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,6,7),true,(64439/500000)⟩,
    ⟨areaIndex (0,2,3),true,(11857/125000)⟩,
    ⟨areaIndex (0,2,8),true,(238583/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(23703/250000)⟩,
    ⟨areaIndex (4,5,7),true,(66733/500000)⟩,
    ⟨areaIndex (1,4,7),true,(4447/25000)⟩,
    ⟨areaIndex (0,6,7),true,(20063/200000)⟩,
    ⟨areaIndex (0,3,9),true,(83149/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[544,
    489,
    6,
    545,
    15,
    496,
    12],⟨areaIndex (4,6,8),true,(140433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[545,
    490,
    7,
    546,
    15,
    496,
    9],⟨areaIndex (4,6,9),true,(13959/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[508,
    493,
    499,
    507,
    3,
    561,
    4],⟨areaIndex (0,2,9),true,(167359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[509,
    494,
    500,
    508,
    12,
    19,
    16],⟨areaIndex (0,7,9),true,(11257/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[510,
    495,
    501,
    509,
    7,
    8,
    15],⟨areaIndex (5,7,9),true,(79297/500000)⟩⟩,
    .regular ⟨.polynomial 22,[544,
    12,
    502],⟨areaIndex (0,3,8),true,(176149/500000)⟩⟩,
    .regular ⟨.polynomial 8,[556,
    12,
    6],⟨areaIndex (0,4,7),true,(322193/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[557,
    548,
    6],⟨areaIndex (0,4,8),true,(326433/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,4,8),true,(326433/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(322193/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(176149/500000)⟩,
    ⟨areaIndex (5,7,9),true,(79297/500000)⟩,
    ⟨areaIndex (0,7,9),true,(11257/50000)⟩,
    ⟨areaIndex (0,2,9),true,(167359/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(13959/100000)⟩,
    ⟨areaIndex (4,6,8),true,(140433/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 10,[558,
    59,
    6],⟨areaIndex (0,4,9),true,(326433/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[548,
    5,
    489],⟨areaIndex (0,7,8),true,(20557/50000)⟩⟩,
    .regular ⟨.polynomial 26,[501,
    18,
    490],⟨areaIndex (4,7,8),true,(150873/500000)⟩⟩,
    .regular ⟨.polynomial 14,[495,
    6,
    491],⟨areaIndex (5,7,8),true,(172297/500000)⟩⟩,
    .regular ⟨.polynomial 18,[576,
    2,
    573,
    4,
    560],⟨areaIndex (0,1,8),true,(167329/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[14,
    512,
    7,
    529,
    528],⟨areaIndex (0,3,7),true,(56459/500000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    512,
    10,
    519,
    565],⟨areaIndex (4,7,9),true,(28937/250000)⟩⟩,
    .regular ⟨.polynomial 20,[6,
    512,
    554,
    520,
    505],⟨areaIndex (0,3,9),true,(166299/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,9),true,(166299/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(28937/250000)⟩,
    ⟨areaIndex (0,3,7),true,(56459/500000)⟩,
    ⟨areaIndex (0,1,8),true,(167329/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(172297/500000)⟩,
    ⟨areaIndex (4,7,8),true,(150873/500000)⟩,
    ⟨areaIndex (0,7,8),true,(20557/50000)⟩,
    ⟨areaIndex (0,4,9),true,(326433/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 4,[566,
    6,
    9,
    557,
    562],⟨areaIndex (0,6,7),true,(25079/250000)⟩⟩,
    .regular ⟨.polynomial 7,[547,
    6,
    22,
    513,
    544],⟨areaIndex (4,5,7),true,(133467/1000000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [8,
    527] ⟨areaIndex (0,2,8),true,(119293/500000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [16,
    570] ⟨areaIndex (0,2,3),true,(94857/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[564,
    509,
    3,
    565,
    11,
    515,
    5],⟨areaIndex (4,6,9),true,(17449/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[527,
    512,
    518,
    526,
    1,
    580,
    2],⟨areaIndex (0,2,9),true,(523/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[528,
    513,
    519,
    527,
    8,
    15,
    12],⟨areaIndex (0,7,9),true,(112571/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[529,
    514,
    520,
    528,
    26,
    5,
    11],⟨areaIndex (5,7,9),true,(31719/200000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,7,9),true,(31719/200000)⟩,
    ⟨areaIndex (0,7,9),true,(112571/500000)⟩,
    ⟨areaIndex (0,2,9),true,(523/3125)⟩,
    ⟨areaIndex (4,6,9),true,(17449/125000)⟩,
    ⟨areaIndex (0,2,3),true,(94857/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(119293/500000)⟩,
    ⟨areaIndex (4,5,7),true,(133467/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(25079/250000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 22,[563,
    8,
    521],⟨areaIndex (0,3,8),true,(352299/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[575,
    8,
    25],⟨areaIndex (0,4,7),true,(161097/500000)⟩⟩,
    .regular ⟨.polynomial 10,[576,
    77,
    5],⟨areaIndex (0,4,9),true,(65287/200000)⟩⟩,
    .regular ⟨.polynomial 11,[566,
    4,
    507],⟨areaIndex (0,7,8),true,(205571/500000)⟩⟩,
    .regular ⟨.polynomial 26,[519,
    13,
    508],⟨areaIndex (4,7,8),true,(75437/250000)⟩⟩,
    .regular ⟨.polynomial 14,[513,
    5,
    509],⟨areaIndex (5,7,8),true,(68919/200000)⟩⟩,
    .regular ⟨.polynomial 16,[17,
    537,
    22,
    104,
    582],⟨areaIndex (1,4,8),true,(3531/15625)⟩⟩,
    .regular ⟨.polynomial 39,[9,
    536,
    4,
    545,
    582],⟨areaIndex (2,4,9),true,(103623/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,4,9),true,(103623/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(3531/15625)⟩,
    ⟨areaIndex (5,7,8),true,(68919/200000)⟩,
    ⟨areaIndex (4,7,8),true,(75437/250000)⟩,
    ⟨areaIndex (0,7,8),true,(205571/500000)⟩,
    ⟨areaIndex (0,4,9),true,(65287/200000)⟩,
    ⟨areaIndex (0,4,7),true,(161097/500000)⟩,
    ⟨areaIndex (0,3,8),true,(352299/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 27,[12,
    531,
    7,
    548,
    547],⟨areaIndex (0,3,7),true,(112919/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[563,
    143,
    2,
    146,
    555],⟨areaIndex (1,4,7),true,(177881/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[564,
    5,
    0,
    530,
    561],⟨areaIndex (4,5,7),true,(33367/250000)⟩⟩,
    .support 21 ⟨areaIndex (0,7,8),areaIndex (2,7,8),areaIndex (0,2,8),(1023/1000)⟩ [7,
    544] ⟨areaIndex (0,2,8),true,(238587/1000000)⟩,
    .support 28 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [14,
    587] ⟨areaIndex (0,2,3),true,(47429/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[595,
    548,
    582,
    594,
    11,
    549,
    2],⟨areaIndex (4,6,7),true,(128879/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,8,true⟩,[582,
    527,
    21,
    583,
    30,
    534,
    9],⟨areaIndex (4,6,8),true,(70217/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[545,
    530,
    536,
    544,
    2,
    598,
    3],⟨areaIndex (0,2,9),true,(167361/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,2,9),true,(167361/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(70217/500000)⟩,
    ⟨areaIndex (4,6,7),true,(128879/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(47429/500000)⟩,
    ⟨areaIndex (0,2,8),true,(238587/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(33367/250000)⟩,
    ⟨areaIndex (1,4,7),true,(177881/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(112919/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[546,
    531,
    537,
    545,
    7,
    14,
    12],⟨areaIndex (0,7,9),true,(28143/125000)⟩⟩,
    .regular ⟨.polynomial 8,[591,
    24,
    3],⟨areaIndex (0,4,7),true,(64439/200000)⟩⟩,
    .regular ⟨.polynomial 9,[592,
    583,
    3],⟨areaIndex (0,4,8),true,(163217/500000)⟩⟩,
    .regular ⟨.polynomial 11,[582,
    2,
    523],⟨areaIndex (0,7,8),true,(51393/125000)⟩⟩,
    .regular ⟨.polynomial 18,[608,
    0,
    605,
    1,
    592],⟨areaIndex (0,1,8),true,(167331/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[18,
    543,
    4,
    550,
    596],⟨areaIndex (4,7,9),true,(115749/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[596,
    2,
    4,
    587,
    592],⟨areaIndex (0,6,7),true,(100317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,4,9,true⟩,[591,
    536,
    0,
    592,
    20,
    542,
    1],⟨areaIndex (4,6,9),true,(139593/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,9),true,(139593/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(100317/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(115749/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(167331/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(51393/125000)⟩,
    ⟨areaIndex (0,4,8),true,(163217/500000)⟩,
    ⟨areaIndex (0,4,7),true,(64439/200000)⟩,
    ⟨areaIndex (0,7,9),true,(28143/125000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[568,
    528,
    566,
    170,
    610,
    1,
    589],⟨areaIndex (0,6,9),true,(23461/250000)⟩⟩,
    .regular ⟨.polynomial 8,[599,
    2,
    11],⟨areaIndex (0,4,7),true,(80549/250000)⟩⟩,
    .regular ⟨.polynomial 10,[600,
    1,
    2],⟨areaIndex (0,4,9),true,(326437/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[542,
    5,
    531],⟨areaIndex (4,7,8),true,(301749/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1,
    549,
    591,
    557,
    542],⟨areaIndex (0,3,9),true,(166301/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[592,
    0,
    550],⟨areaIndex (0,3,8),true,(352301/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,3,8),true,(352301/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(166301/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(301749/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(326437/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(80549/250000)⟩,
    ⟨areaIndex (0,6,9),true,(23461/250000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def bounds : List Endpoint := state66

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage74Coordinates.final_holds S ht hg
  have hs := Context26.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed86 S ht hg hbox hs,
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
  exact h67

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,3,4),true,(323659/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,3,9),false,(110793/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound204 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,5,9),true,(126493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound209 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound772 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (3,4,5),true,(1637/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound888 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,7,9),true,(45207/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound898 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,3,5),true,(327239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound900 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,5,7),true,(167127/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound903 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,7,8),true,(91707/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound970 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,3,8),true,(308449/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1022 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,2,9),true,(68829/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1031 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,2,5),true,(156517/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1033 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (1,5,9),true,(308267/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1078 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (2,5,9),true,(58327/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1104 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (3,5,7),true,(23703/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (5,7,8),true,(68919/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (2,4,9),true,(103623/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1175 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,2,9),true,(167361/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1179 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,4,8),true,(163217/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1180 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,7,8),true,(51393/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1181 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,1,8),true,(167331/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1183 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,6,7),true,(100317/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1187 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,6,9),true,(23461/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,4,7),true,(80549/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,4,9),true,(326437/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1194 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (4,7,8),true,(301749/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1198 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,3,9),true,(166301/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context26.given) :
    (⟨areaIndex (0,3,8),true,(352301/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage74Areas
