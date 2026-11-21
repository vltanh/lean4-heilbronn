module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage72Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage73Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 73 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage73Areas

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
local notation "facts" => Context25.facts

theorem previous72 (hg : AllHold (SFact.Holds W) Context25.given) :
    AllHold (SFact.Holds W) Context24.given := by
  have hn : Context24.given.all (Context25.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(227431846553/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (227431846553/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(24619069/31250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (24619069/31250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(148361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound38 S ht (previous72 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound46 S ht (previous72 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound48 S ht (previous72 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound50 S ht (previous72 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,9) false false [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12])] (144402968431/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(182181102931/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,9) false false [((1),[5,12]),
    ((-1),[0,12])] (182181102931/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(38963/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound76 S ht (previous72 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(33029/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound84 S ht (previous72 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(162249/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound88 S ht (previous72 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(59905613271/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (59905613271/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(288173/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound94 S ht (previous72 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (6218559153/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(521687/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (521687/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(157093/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound108 S ht (previous72 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound112 S ht (previous72 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (3682767397/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(70361/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage72Areas.bound186 S ht (previous72 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(49136329381/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (49136329381/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(156267377/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (156267377/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(162663/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,8,9) false false [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12])] (162663/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hbox : Box.Holds Stage73Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),false,(162663/500000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(156267377/250000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(49136329381/250000000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(70361/250000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(301201/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(279/1000)⟩,
    ⟨areaIndex (1,5,7),true,(157093/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(521687/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩,
    ⟨areaIndex (1,3,8),true,(288173/1000000)⟩,
    ⟨areaIndex (1,3,5),false,(59905613271/62500000000)⟩,
    ⟨areaIndex (1,3,5),true,(162249/500000)⟩,
    ⟨areaIndex (1,2,9),true,(33029/250000)⟩,
    ⟨areaIndex (1,2,5),true,(38963/125000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(182181102931/250000000000)⟩,
    ⟨areaIndex (0,5,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩,
    ⟨areaIndex (0,4,9),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,8),true,(323403/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(148361/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(216737/250000)⟩,
    ⟨areaIndex (0,3,4),false,(24619069/31250000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(227431846553/500000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,8) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (3,4,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨0,1,3,4,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨1,2,3,5,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def terms8 : SignedPoly := [((-1),[(3,4,8)]),
    ((1),[(0,3,4)]),
    ((-93/125),[])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (3,8,4,0)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((-1),[(3,7,8)]),
    ((1),[(1,7,8)]),
    ((-279/625),[])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (7,3,8,1)) (ps := [9]) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((1),[(4,7,8)]),
    ((-1),[(3,7,8)]),
    ((-279/625),[])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,7,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((1),[(5,7,8)]),
    ((-1),[(3,7,8)]),
    ((-279/625),[])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,5,7,3)) (ps := [9]) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[(0,3,8),
    (2,3,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,2,8)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((-1),[(0,1,4),
    (0,4,9)]),
    ((-1023/1000),[(0,1,4)]),
    ((1023/1000),[(0,1,9)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((-1),[(3,6,8),
    (1,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(1,6,8)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((-1),[(3,4,8),
    (2,3,8)]),
    ((1023/1000),[(3,4,8)]),
    ((-1023/1000),[(2,4,8)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .affine (0,3,8,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,4,6,7)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,4,6,8)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,4,6,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,2,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,3,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,3,8,9)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,5,6,7)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,5,6,8)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,5,6,9)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (3,6,8,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (0,3,4,6)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨8,0,1,3,6⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨3,1,5,7,8⟩
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨8,0,1,3,4⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def terms37 : SignedPoly := [((-1),[(0,3,8),
    (3,7,8)]),
    ((-1023/1000),[(0,3,8)]),
    ((1023/1000),[(0,7,8)])]
def clause37 : Clause := [(terms37.index facts).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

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
    clause38]

def steps0 : List Step := [.regular ⟨.polynomial 0,[56,
    59,
    49],⟨areaIndex (4,6,8),false,(61731/125000)⟩⟩,
    .regular ⟨.polynomial 1,[22,
    21,
    12],⟨areaIndex (4,8,9),false,(733/3125)⟩⟩,
    .regular ⟨.polynomial 2,[75,
    59,
    74,
    63,
    66],⟨areaIndex (0,1,8),true,(7163/50000)⟩⟩,
    .regular ⟨.polynomial 3,[58,
    14,
    49,
    23,
    1],⟨areaIndex (0,3,9),true,(79153/500000)⟩⟩,
    .regular ⟨.polynomial 4,[49,
    36,
    48,
    44,
    45],⟨areaIndex (1,2,8),true,(24157/200000)⟩⟩,
    .regular ⟨.polynomial 5,[47,
    27,
    45,
    28,
    22],⟨areaIndex (1,3,4),true,(201157/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    15,
    44,
    28,
    41],⟨areaIndex (3,4,5),true,(63963/500000)⟩⟩,
    .regular ⟨.polynomial 7,[38,
    18,
    37,
    23,
    8],⟨areaIndex (1,3,9),true,(112689/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,9),true,(112689/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(63963/500000)⟩,
    ⟨areaIndex (1,3,4),true,(201157/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(24157/200000)⟩,
    ⟨areaIndex (0,3,9),true,(79153/500000)⟩,
    ⟨areaIndex (0,1,8),true,(7163/50000)⟩,
    ⟨areaIndex (4,8,9),false,(733/3125)⟩,
    ⟨areaIndex (4,6,8),false,(61731/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[29],⟨areaIndex (0,3,4),true,(4043/12500)⟩⟩,
    .regular ⟨.polynomial 9,[22],⟨areaIndex (1,7,8),true,(124927/500000)⟩⟩,
    .regular ⟨.polynomial 10,[23],⟨areaIndex (4,7,8),true,(124927/500000)⟩⟩,
    .regular ⟨.polynomial 11,[24],⟨areaIndex (5,7,8),true,(124927/500000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [73,
    40] ⟨areaIndex (0,2,8),true,(189903/1000000)⟩,
    .support 13 ⟨areaIndex (0,1,4),areaIndex (0,4,9),areaIndex (0,1,9),(1023/1000)⟩ [85,
    67] ⟨areaIndex (0,1,9),true,(121469/1000000)⟩,
    .support 14 ⟨areaIndex (3,6,8),areaIndex (1,3,8),areaIndex (1,6,8),(1023/1000)⟩ [29,
    53] ⟨areaIndex (1,6,8),true,(110361/1000000)⟩,
    .support 15 ⟨areaIndex (3,4,8),areaIndex (2,3,8),areaIndex (2,4,8),(1023/1000)⟩ [37,
    43] ⟨areaIndex (2,4,8),true,(558/3125)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,8),true,(558/3125)⟩,
    ⟨areaIndex (1,6,8),true,(110361/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(121469/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(189903/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(124927/500000)⟩,
    ⟨areaIndex (4,7,8),true,(124927/500000)⟩,
    ⟨areaIndex (1,7,8),true,(124927/500000)⟩,
    ⟨areaIndex (0,3,4),true,(4043/12500)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [49,
    53] ⟨areaIndex (1,4,7),true,(38491/250000)⟩,
    .support 17 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [1,
    38] ⟨areaIndex (2,3,4),true,(105153/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[89,
    54,
    77,
    88,
    14,
    10,
    38],⟨areaIndex (3,6,9),true,(110377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[85,
    43,
    72,
    84,
    77,
    45,
    29],⟨areaIndex (4,6,7),true,(3793/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[86,
    44,
    73,
    85,
    75,
    45,
    28],⟨areaIndex (4,6,9),true,(3793/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,8,true⟩,[84,
    40,
    74,
    83,
    78,
    43,
    30],⟨areaIndex (4,6,8),true,(34417/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,3,8,true⟩,[78,
    0,
    71,
    81,
    82,
    43],⟨areaIndex (3,6,8),false,(17/32)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,5,8,false⟩,[79,
    1,
    72,
    82,
    75,
    32],⟨areaIndex (5,6,8),false,(308519/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,8),false,(308519/500000)⟩,
    ⟨areaIndex (3,6,8),false,(17/32)⟩,
    ⟨areaIndex (4,6,8),true,(34417/250000)⟩,
    ⟨areaIndex (4,6,9),true,(3793/31250)⟩,
    ⟨areaIndex (4,6,7),true,(3793/31250)⟩,
    ⟨areaIndex (3,6,9),true,(110377/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(105153/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(38491/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,7,8,true⟩,[80,
    2,
    73,
    83,
    71,
    31],⟨areaIndex (6,7,8),false,(357633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[77,
    29,
    74,
    78,
    98,
    67,
    65],⟨areaIndex (1,3,6),true,(13877/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[78,
    30,
    75,
    79,
    95,
    59,
    16],⟨areaIndex (1,6,7),true,(133553/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[79,
    31,
    76,
    80,
    13,
    58,
    57],⟨areaIndex (1,6,9),true,(29597/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[79,
    31,
    76,
    81,
    102,
    72,
    71],⟨areaIndex (1,2,6),true,(125903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[68,
    40,
    59,
    21,
    102,
    89],⟨areaIndex (0,3,9),false,(110793/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[69,
    41,
    60,
    22,
    68,
    23,
    39],⟨areaIndex (4,5,9),true,(126039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[52,
    37,
    42,
    51,
    104,
    103,
    28],⟨areaIndex (0,1,9),true,(29049/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,1,9),true,(29049/200000)⟩,
    ⟨areaIndex (4,5,9),true,(126039/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(110793/250000)⟩,
    ⟨areaIndex (1,2,6),true,(125903/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(29597/250000)⟩,
    ⟨areaIndex (1,6,7),true,(133553/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(13877/100000)⟩,
    ⟨areaIndex (6,7,8),false,(357633/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[53,
    38,
    43,
    52,
    100,
    99,
    19],⟨areaIndex (0,2,9),true,(155559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,8,false⟩,[54,
    39,
    44,
    53,
    50,
    42],⟨areaIndex (5,8,9),false,(7619/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,0,5,false⟩,[51,
    36,
    45,
    50,
    97,
    86],⟨areaIndex (0,5,9),false,(182181/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[52,
    37,
    46,
    51,
    80,
    79,
    30],⟨areaIndex (1,2,9),true,(132299/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[82,
    32,
    47],⟨areaIndex (0,3,8),true,(172153/500000)⟩⟩,
    .regular ⟨.polynomial 19,[96,
    87,
    17],⟨areaIndex (0,4,7),true,(19211/62500)⟩⟩,
    .regular ⟨.polynomial 20,[97,
    87,
    16],⟨areaIndex (0,4,8),true,(80917/250000)⟩⟩,
    .regular ⟨.polynomial 21,[98,
    87,
    18],⟨areaIndex (0,4,9),true,(19211/62500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,9),true,(19211/62500)⟩,
    ⟨areaIndex (0,4,8),true,(80917/250000)⟩,
    ⟨areaIndex (0,4,7),true,(19211/62500)⟩,
    ⟨areaIndex (0,3,8),true,(172153/500000)⟩,
    ⟨areaIndex (1,2,9),true,(132299/1000000)⟩,
    ⟨areaIndex (0,5,9),false,(182181/250000)⟩,
    ⟨areaIndex (5,8,9),false,(7619/25000)⟩,
    ⟨areaIndex (0,2,9),true,(155559/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 22,[74,
    11,
    64],⟨areaIndex (1,2,5),true,(311903/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[75,
    15,
    60],⟨areaIndex (1,3,5),true,(32477/100000)⟩⟩,
    .regular ⟨.polynomial 24,[72,
    34,
    53],⟨areaIndex (1,3,8),true,(298689/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[77,
    16,
    48],⟨areaIndex (1,5,7),true,(319553/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[78,
    29,
    48],⟨areaIndex (1,5,8),true,(296361/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[79,
    17,
    48],⟨areaIndex (1,5,9),true,(76097/250000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    27,
    46],⟨areaIndex (3,6,8),true,(296377/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[120,
    8,
    119,
    10,
    111],⟨areaIndex (0,1,8),true,(160143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,8),true,(160143/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(296377/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(76097/250000)⟩,
    ⟨areaIndex (1,5,8),true,(296361/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(319553/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(298689/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(32477/100000)⟩,
    ⟨areaIndex (1,2,5),true,(311903/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[15,
    68,
    8,
    75,
    18],⟨areaIndex (2,4,9),true,(97147/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[9,
    60,
    95,
    69,
    47],⟨areaIndex (0,3,9),true,(158743/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[95,
    5,
    9,
    7,
    91],⟨areaIndex (1,2,8),true,(125951/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    73,
    8,
    44,
    68],⟨areaIndex (1,3,4),true,(13803/62500)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    61,
    90,
    74,
    87],⟨areaIndex (3,4,5),true,(130353/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[7,
    64,
    83,
    69,
    19],⟨areaIndex (1,3,9),true,(60633/500000)⟩⟩,
    .regular ⟨.polynomial 30,[92,
    43,
    37,
    63,
    89],⟨areaIndex (4,5,7),true,(111337/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [18,
    83] ⟨areaIndex (0,2,8),true,(55089/250000)⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,8),true,(55089/250000)⟩,
    ⟨areaIndex (4,5,7),true,(111337/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(60633/500000)⟩,
    ⟨areaIndex (3,4,5),true,(130353/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(13803/62500)⟩,
    ⟨areaIndex (1,2,8),true,(125951/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(158743/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(97147/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.support 14 ⟨areaIndex (3,6,8),areaIndex (1,3,8),areaIndex (1,6,8),(1023/1000)⟩ [9,
    95] ⟨areaIndex (1,6,8),true,(14527/125000)⟩,
    .support 16 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [13,
    94] ⟨areaIndex (1,4,7),true,(78297/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[129,
    94,
    117,
    128,
    8,
    4,
    78],⟨areaIndex (3,6,9),true,(5611/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[125,
    83,
    112,
    124,
    50,
    41,
    6],⟨areaIndex (3,4,6),true,(137549/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[126,
    84,
    113,
    125,
    22,
    86,
    5],⟨areaIndex (4,6,7),true,(123963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[127,
    85,
    114,
    126,
    21,
    12,
    30],⟨areaIndex (4,6,9),true,(64481/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,8,true⟩,[125,
    81,
    115,
    124,
    23,
    84,
    71],⟨areaIndex (4,6,8),true,(137697/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[115,
    67,
    112,
    116,
    136,
    21,
    20],⟨areaIndex (1,3,6),true,(139927/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,3,6),true,(139927/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(137697/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(64481/500000)⟩,
    ⟨areaIndex (4,6,7),true,(123963/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(137549/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(5611/50000)⟩,
    ⟨areaIndex (1,4,7),true,(78297/500000)⟩,
    ⟨areaIndex (1,6,8),true,(14527/125000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[116,
    68,
    113,
    117,
    133,
    20,
    54],⟨areaIndex (1,6,7),true,(134129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[117,
    69,
    114,
    118,
    33,
    19,
    95],⟨areaIndex (1,6,9),true,(379/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[31,
    69,
    114,
    119,
    140,
    25,
    30],⟨areaIndex (1,2,6),true,(125951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[106,
    78,
    97,
    13,
    105,
    14,
    76],⟨areaIndex (4,5,9),true,(63201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[89,
    74,
    79,
    88,
    141,
    140,
    20],⟨areaIndex (0,1,9),true,(74489/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[90,
    75,
    80,
    89,
    137,
    136,
    13],⟨areaIndex (0,2,9),true,(162293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[87,
    72,
    81,
    86,
    115,
    29,
    19],⟨areaIndex (1,2,9),true,(26631/200000)⟩⟩,
    .regular ⟨.polynomial 31,[130,
    133,
    11],⟨areaIndex (0,3,4),true,(323549/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,4),true,(323549/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(26631/200000)⟩,
    ⟨areaIndex (0,2,9),true,(162293/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(74489/500000)⟩,
    ⟨areaIndex (4,5,9),true,(63201/500000)⟩,
    ⟨areaIndex (1,2,6),true,(125951/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(379/3125)⟩,
    ⟨areaIndex (1,6,7),true,(134129/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 18,[118,
    22,
    83],⟨areaIndex (0,3,8),true,(344743/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[132,
    123,
    12],⟨areaIndex (0,4,7),true,(309963/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[133,
    123,
    11],⟨areaIndex (0,4,8),true,(323697/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[134,
    123,
    13],⟨areaIndex (0,4,9),true,(157481/500000)⟩⟩,
    .regular ⟨.polynomial 22,[110,
    9,
    100],⟨areaIndex (1,2,5),true,(311951/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[111,
    13,
    96],⟨areaIndex (1,3,5),true,(325927/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[108,
    24,
    89],⟨areaIndex (1,3,8),true,(153633/500000)⟩⟩,
    .regular ⟨.polynomial 25,[113,
    14,
    84],⟨areaIndex (1,5,7),true,(320129/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,5,7),true,(320129/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(153633/500000)⟩,
    ⟨areaIndex (1,3,5),true,(325927/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(311951/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(157481/500000)⟩,
    ⟨areaIndex (0,4,8),true,(323697/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(309963/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(344743/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 26,[114,
    23,
    84],⟨areaIndex (1,5,8),true,(37777/125000)⟩⟩,
    .regular ⟨.polynomial 27,[115,
    15,
    84],⟨areaIndex (1,5,9),true,(3841/12500)⟩⟩,
    .regular ⟨.polynomial 28,[93,
    23,
    82],⟨areaIndex (3,6,8),true,(14911/50000)⟩⟩,
    .regular ⟨.polynomial 2,[156,
    8,
    155,
    10,
    147],⟨areaIndex (0,1,8),true,(160301/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[0,
    1,
    133,
    5,
    144],⟨areaIndex (1,6,8),true,(117123/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[15,
    105,
    9,
    112,
    55],⟨areaIndex (2,4,9),true,(12519/125000)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    97,
    132,
    106,
    84],⟨areaIndex (0,3,9),true,(161751/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[132,
    6,
    10,
    8,
    128],⟨areaIndex (1,2,8),true,(64663/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,8),true,(64663/500000)⟩,
    ⟨areaIndex (0,3,9),true,(161751/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(12519/125000)⟩,
    ⟨areaIndex (1,6,8),true,(117123/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(160301/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(14911/50000)⟩,
    ⟨areaIndex (1,5,9),true,(3841/12500)⟩,
    ⟨areaIndex (1,5,8),true,(37777/125000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 5,[10,
    110,
    9,
    35,
    105],⟨areaIndex (1,3,4),true,(224561/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    98,
    127,
    111,
    124],⟨areaIndex (3,4,5),true,(13081/100000)⟩⟩,
    .regular ⟨.polynomial 7,[8,
    101,
    120,
    106,
    56],⟨areaIndex (1,3,9),true,(30537/250000)⟩⟩,
    .regular ⟨.polynomial 30,[129,
    80,
    33,
    100,
    126],⟨areaIndex (4,5,7),true,(111661/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [19,
    120] ⟨areaIndex (0,2,8),true,(55159/250000)⟩,
    .support 16 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [13,
    130] ⟨areaIndex (1,4,7),true,(39219/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[165,
    130,
    153,
    164,
    7,
    3,
    114],⟨areaIndex (3,6,9),true,(14127/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[161,
    119,
    148,
    160,
    23,
    77,
    5],⟨areaIndex (3,4,6),true,(17203/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6),true,(17203/125000)⟩,
    ⟨areaIndex (3,6,9),true,(14127/125000)⟩,
    ⟨areaIndex (1,4,7),true,(39219/250000)⟩,
    ⟨areaIndex (0,2,8),true,(55159/250000)⟩,
    ⟨areaIndex (4,5,7),true,(111661/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(30537/250000)⟩,
    ⟨areaIndex (3,4,5),true,(13081/100000)⟩,
    ⟨areaIndex (1,3,4),true,(224561/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[162,
    120,
    149,
    161,
    22,
    122,
    4],⟨areaIndex (4,6,7),true,(2487/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[163,
    121,
    150,
    162,
    21,
    11,
    29],⟨areaIndex (4,6,9),true,(5289/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,8,true⟩,[161,
    117,
    151,
    160,
    23,
    120,
    107],⟨areaIndex (4,6,8),true,(1377/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[151,
    103,
    148,
    152,
    172,
    21,
    20],⟨areaIndex (1,3,6),true,(140971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[152,
    104,
    149,
    153,
    169,
    20,
    90],⟨areaIndex (1,6,7),true,(13419/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[153,
    105,
    150,
    154,
    32,
    19,
    131],⟨areaIndex (1,6,9),true,(121991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[67,
    105,
    150,
    155,
    176,
    25,
    31],⟨areaIndex (1,2,6),true,(126067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[142,
    114,
    133,
    12,
    141,
    13,
    112],⟨areaIndex (4,5,9),true,(126471/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,5,9),true,(126471/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126067/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(121991/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(13419/100000)⟩,
    ⟨areaIndex (1,3,6),true,(140971/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(1377/10000)⟩,
    ⟨areaIndex (4,6,9),true,(5289/40000)⟩,
    ⟨areaIndex (4,6,7),true,(2487/20000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[125,
    110,
    115,
    124,
    177,
    176,
    20],⟨areaIndex (0,1,9),true,(149013/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[126,
    111,
    116,
    125,
    173,
    172,
    12],⟨areaIndex (0,2,9),true,(32471/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[123,
    108,
    117,
    122,
    151,
    29,
    18],⟨areaIndex (1,2,9),true,(1337/10000)⟩⟩,
    .regular ⟨.polynomial 31,[166,
    169,
    11],⟨areaIndex (0,3,4),true,(40453/125000)⟩⟩,
    .regular ⟨.polynomial 18,[154,
    21,
    119],⟨areaIndex (0,3,8),true,(347751/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[168,
    159,
    12],⟨areaIndex (0,4,7),true,(6207/20000)⟩⟩,
    .regular ⟨.polynomial 20,[169,
    159,
    11],⟨areaIndex (0,4,8),true,(3237/10000)⟩⟩,
    .regular ⟨.polynomial 21,[170,
    159,
    13],⟨areaIndex (0,4,9),true,(12729/40000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,9),true,(12729/40000)⟩,
    ⟨areaIndex (0,4,8),true,(3237/10000)⟩,
    ⟨areaIndex (0,4,7),true,(6207/20000)⟩,
    ⟨areaIndex (0,3,8),true,(347751/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(40453/125000)⟩,
    ⟨areaIndex (1,2,9),true,(1337/10000)⟩,
    ⟨areaIndex (0,2,9),true,(32471/200000)⟩,
    ⟨areaIndex (0,1,9),true,(149013/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 22,[146,
    9,
    136],⟨areaIndex (1,2,5),true,(312067/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[147,
    13,
    132],⟨areaIndex (1,3,5),true,(326971/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[144,
    23,
    125],⟨areaIndex (1,3,8),true,(77037/250000)⟩⟩,
    .regular ⟨.polynomial 25,[149,
    14,
    120],⟨areaIndex (1,5,7),true,(32019/100000)⟩⟩,
    .regular ⟨.polynomial 26,[150,
    31,
    120],⟨areaIndex (1,5,8),true,(303123/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[151,
    15,
    120],⟨areaIndex (1,5,9),true,(307991/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[129,
    23,
    118],⟨areaIndex (3,6,8),true,(37377/125000)⟩⟩,
    .regular ⟨.polynomial 2,[192,
    8,
    191,
    10,
    183],⟨areaIndex (0,1,8),true,(161367/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,1,8),true,(161367/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(37377/125000)⟩,
    ⟨areaIndex (1,5,9),true,(307991/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(303123/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(32019/100000)⟩,
    ⟨areaIndex (1,3,8),true,(77037/250000)⟩,
    ⟨areaIndex (1,3,5),true,(326971/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312067/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 32,[0,
    1,
    169,
    5,
    180],⟨areaIndex (1,6,8),true,(117933/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[15,
    141,
    9,
    148,
    91],⟨areaIndex (2,4,9),true,(2017/20000)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    133,
    168,
    142,
    120],⟨areaIndex (0,3,9),true,(32609/200000)⟩⟩,
    .regular ⟨.polynomial 4,[168,
    6,
    10,
    8,
    164],⟨areaIndex (1,2,8),true,(64869/500000)⟩⟩,
    .regular ⟨.polynomial 5,[10,
    146,
    9,
    34,
    141],⟨areaIndex (1,3,4),true,(225499/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    134,
    163,
    147,
    160],⟨areaIndex (3,4,5),true,(65463/500000)⟩⟩,
    .regular ⟨.polynomial 7,[8,
    137,
    156,
    142,
    92],⟨areaIndex (1,3,9),true,(24473/200000)⟩⟩,
    .regular ⟨.polynomial 30,[165,
    116,
    33,
    136,
    162],⟨areaIndex (4,5,7),true,(22339/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,5,7),true,(22339/200000)⟩,
    ⟨areaIndex (1,3,9),true,(24473/200000)⟩,
    ⟨areaIndex (3,4,5),true,(65463/500000)⟩,
    ⟨areaIndex (1,3,4),true,(225499/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(64869/500000)⟩,
    ⟨areaIndex (0,3,9),true,(32609/200000)⟩,
    ⟨areaIndex (2,4,9),true,(2017/20000)⟩,
    ⟨areaIndex (1,6,8),true,(117933/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [19,
    156] ⟨areaIndex (0,2,8),true,(222561/1000000)⟩,
    .support 16 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [13,
    166] ⟨areaIndex (1,4,7),true,(78453/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[201,
    166,
    189,
    200,
    7,
    3,
    150],⟨areaIndex (3,6,9),true,(4533/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[197,
    155,
    184,
    196,
    23,
    113,
    5],⟨areaIndex (3,4,6),true,(2753/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[198,
    156,
    185,
    197,
    22,
    158,
    4],⟨areaIndex (4,6,7),true,(62203/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[199,
    157,
    186,
    198,
    21,
    11,
    29],⟨areaIndex (4,6,9),true,(133181/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[186,
    138,
    183,
    187,
    207,
    20,
    19],⟨areaIndex (1,3,6),true,(70589/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[187,
    139,
    184,
    188,
    204,
    19,
    125],⟨areaIndex (1,6,7),true,(134197/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,7),true,(134197/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(70589/500000)⟩,
    ⟨areaIndex (4,6,9),true,(133181/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(62203/500000)⟩,
    ⟨areaIndex (3,4,6),true,(2753/20000)⟩,
    ⟨areaIndex (3,6,9),true,(4533/40000)⟩,
    ⟨areaIndex (1,4,7),true,(78453/500000)⟩,
    ⟨areaIndex (0,2,8),true,(222561/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[188,
    140,
    185,
    189,
    31,
    18,
    166],⟨areaIndex (1,6,9),true,(122071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[102,
    140,
    185,
    190,
    211,
    24,
    30],⟨areaIndex (1,2,6),true,(126151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[177,
    149,
    168,
    11,
    176,
    12,
    147],⟨areaIndex (4,5,9),true,(15811/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[160,
    145,
    150,
    159,
    212,
    211,
    19],⟨areaIndex (0,1,9),true,(149249/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[161,
    146,
    151,
    160,
    208,
    207,
    11],⟨areaIndex (0,2,9),true,(162781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[158,
    143,
    152,
    157,
    186,
    28,
    17],⟨areaIndex (1,2,9),true,(16723/125000)⟩⟩,
    .regular ⟨.polynomial 31,[201,
    204,
    10],⟨areaIndex (0,3,4),true,(6473/20000)⟩⟩,
    .regular ⟨.polynomial 18,[189,
    20,
    154],⟨areaIndex (0,3,8),true,(69809/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,8),true,(69809/200000)⟩,
    ⟨areaIndex (0,3,4),true,(6473/20000)⟩,
    ⟨areaIndex (1,2,9),true,(16723/125000)⟩,
    ⟨areaIndex (0,2,9),true,(162781/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(149249/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(15811/125000)⟩,
    ⟨areaIndex (1,2,6),true,(126151/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(122071/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 19,[203,
    194,
    11],⟨areaIndex (0,4,7),true,(155203/500000)⟩⟩,
    .regular ⟨.polynomial 21,[204,
    193,
    11],⟨areaIndex (0,4,9),true,(319181/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[180,
    8,
    170],⟨areaIndex (1,2,5),true,(312151/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[181,
    12,
    166],⟨areaIndex (1,3,5),true,(163589/500000)⟩⟩,
    .regular ⟨.polynomial 24,[178,
    21,
    159],⟨areaIndex (1,3,8),true,(61673/200000)⟩⟩,
    .regular ⟨.polynomial 25,[183,
    13,
    154],⟨areaIndex (1,5,7),true,(320197/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[184,
    29,
    154],⟨areaIndex (1,5,8),true,(303933/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[185,
    14,
    154],⟨areaIndex (1,5,9),true,(308071/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,5,9),true,(308071/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(303933/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(320197/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(61673/200000)⟩,
    ⟨areaIndex (1,3,5),true,(163589/500000)⟩,
    ⟨areaIndex (1,2,5),true,(312151/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(319181/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(155203/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 28,[163,
    21,
    152],⟨areaIndex (3,6,8),true,(11973/40000)⟩⟩,
    .regular ⟨.polynomial 2,[226,
    42,
    225,
    9,
    217],⟨areaIndex (0,1,8),true,(6473/40000)⟩⟩,
    .regular ⟨.polynomial 32,[0,
    1,
    203,
    5,
    214],⟨areaIndex (1,6,8),true,(118251/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[14,
    175,
    9,
    182,
    125],⟨areaIndex (2,4,9),true,(5057/50000)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    167,
    202,
    176,
    154],⟨areaIndex (0,3,9),true,(5107/31250)⟩⟩,
    .regular ⟨.polynomial 4,[202,
    6,
    10,
    8,
    198],⟨areaIndex (1,2,8),true,(25983/200000)⟩⟩,
    .regular ⟨.polynomial 5,[10,
    180,
    9,
    32,
    175],⟨areaIndex (1,3,4),true,(56427/250000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    168,
    197,
    181,
    194],⟨areaIndex (3,4,5),true,(16369/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,5),true,(16369/125000)⟩,
    ⟨areaIndex (1,3,4),true,(56427/250000)⟩,
    ⟨areaIndex (1,2,8),true,(25983/200000)⟩,
    ⟨areaIndex (0,3,9),true,(5107/31250)⟩,
    ⟨areaIndex (2,4,9),true,(5057/50000)⟩,
    ⟨areaIndex (1,6,8),true,(118251/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(6473/40000)⟩,
    ⟨areaIndex (3,6,8),true,(11973/40000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 7,[8,
    171,
    190,
    176,
    126],⟨areaIndex (1,3,9),true,(12239/100000)⟩⟩,
    .regular ⟨.polynomial 30,[199,
    150,
    31,
    170,
    196],⟨areaIndex (4,5,7),true,(111699/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [18,
    190] ⟨areaIndex (0,2,8),true,(223389/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[234,
    199,
    222,
    233,
    6,
    2,
    183],⟨areaIndex (3,6,9),true,(113407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[230,
    188,
    217,
    229,
    21,
    146,
    4],⟨areaIndex (3,4,6),true,(137657/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[231,
    189,
    218,
    230,
    20,
    191,
    3],⟨areaIndex (4,6,7),true,(62207/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[232,
    190,
    219,
    231,
    20,
    10,
    27],⟨areaIndex (4,6,9),true,(133523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[219,
    171,
    216,
    220,
    240,
    19,
    18],⟨areaIndex (1,3,6),true,(141223/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,3,6),true,(141223/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(133523/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(62207/500000)⟩,
    ⟨areaIndex (3,4,6),true,(137657/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(113407/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(223389/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(111699/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(12239/100000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[220,
    172,
    217,
    221,
    237,
    18,
    158],⟨areaIndex (1,6,7),true,(67099/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[221,
    173,
    218,
    222,
    29,
    17,
    199],⟨areaIndex (1,6,9),true,(24421/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[135,
    173,
    218,
    223,
    244,
    23,
    28],⟨areaIndex (1,2,6),true,(31543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[210,
    182,
    201,
    10,
    209,
    11,
    180],⟨areaIndex (4,5,9),true,(31623/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[193,
    178,
    183,
    192,
    245,
    244,
    18],⟨areaIndex (0,1,9),true,(2987/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[194,
    179,
    184,
    193,
    241,
    240,
    10],⟨areaIndex (0,2,9),true,(40741/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[191,
    176,
    185,
    190,
    219,
    27,
    16],⟨areaIndex (1,2,9),true,(66913/500000)⟩⟩,
    .regular ⟨.polynomial 31,[234,
    237,
    10],⟨areaIndex (0,3,4),true,(323657/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,4),true,(323657/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(66913/500000)⟩,
    ⟨areaIndex (0,2,9),true,(40741/250000)⟩,
    ⟨areaIndex (0,1,9),true,(2987/20000)⟩,
    ⟨areaIndex (4,5,9),true,(31623/250000)⟩,
    ⟨areaIndex (1,2,6),true,(31543/250000)⟩,
    ⟨areaIndex (1,6,9),true,(24421/200000)⟩,
    ⟨areaIndex (1,6,7),true,(67099/500000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 18,[222,
    19,
    187],⟨areaIndex (0,3,8),true,(21839/62500)⟩⟩,
    .regular ⟨.polynomial 19,[236,
    227,
    11],⟨areaIndex (0,4,7),true,(155207/500000)⟩⟩,
    .regular ⟨.polynomial 21,[237,
    226,
    11],⟨areaIndex (0,4,9),true,(319523/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[213,
    8,
    203],⟨areaIndex (1,2,5),true,(78043/250000)⟩⟩,
    .regular ⟨.polynomial 23,[214,
    12,
    199],⟨areaIndex (1,3,5),true,(327223/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[211,
    20,
    192],⟨areaIndex (1,3,8),true,(30839/100000)⟩⟩,
    .regular ⟨.polynomial 25,[216,
    13,
    187],⟨areaIndex (1,5,7),true,(160099/500000)⟩⟩,
    .regular ⟨.polynomial 26,[217,
    28,
    187],⟨areaIndex (1,5,8),true,(304251/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,5,8),true,(304251/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(160099/500000)⟩,
    ⟨areaIndex (1,3,8),true,(30839/100000)⟩,
    ⟨areaIndex (1,3,5),true,(327223/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(78043/250000)⟩,
    ⟨areaIndex (0,4,9),true,(319523/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(155207/500000)⟩,
    ⟨areaIndex (0,3,8),true,(21839/62500)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 27,[218,
    14,
    187],⟨areaIndex (1,5,9),true,(61621/200000)⟩⟩,
    .regular ⟨.polynomial 28,[196,
    21,
    185],⟨areaIndex (3,6,8),true,(299407/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[259,
    75,
    258,
    9,
    250],⟨areaIndex (0,1,8),true,(161959/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[0,
    1,
    236,
    5,
    247],⟨areaIndex (1,6,8),true,(1849/15625)⟩⟩,
    .regular ⟨.polynomial 29,[14,
    208,
    9,
    215,
    158],⟨areaIndex (2,4,9),true,(81/800)⟩⟩,
    .regular ⟨.polynomial 3,[10,
    200,
    235,
    209,
    187],⟨areaIndex (0,3,9),true,(4089/25000)⟩⟩,
    .regular ⟨.polynomial 4,[235,
    6,
    10,
    8,
    231],⟨areaIndex (1,2,8),true,(3249/25000)⟩⟩,
    .regular ⟨.polynomial 5,[10,
    213,
    9,
    31,
    208],⟨areaIndex (1,3,4),true,(225749/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,3,4),true,(225749/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(3249/25000)⟩,
    ⟨areaIndex (0,3,9),true,(4089/25000)⟩,
    ⟨areaIndex (2,4,9),true,(81/800)⟩,
    ⟨areaIndex (1,6,8),true,(1849/15625)⟩,
    ⟨areaIndex (0,1,8),true,(161959/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(299407/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(61621/200000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 6,[0,
    201,
    230,
    214,
    227],⟨areaIndex (3,4,5),true,(130957/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[8,
    204,
    223,
    209,
    159],⟨areaIndex (1,3,9),true,(153/1250)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [17,
    222] ⟨areaIndex (0,2,8),true,(13977/62500)⟩,
    .support 16 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [12,
    232] ⟨areaIndex (1,4,7),true,(15691/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[262,
    220,
    249,
    261,
    20,
    178,
    3],⟨areaIndex (3,4,6),true,(68829/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[263,
    221,
    250,
    262,
    19,
    223,
    35],⟨areaIndex (4,6,7),true,(24883/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[264,
    222,
    251,
    263,
    19,
    9,
    26],⟨areaIndex (4,6,9),true,(2673/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[251,
    203,
    248,
    252,
    272,
    18,
    17],⟨areaIndex (1,3,6),true,(141231/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,3,6),true,(141231/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(2673/20000)⟩,
    ⟨areaIndex (4,6,7),true,(24883/200000)⟩,
    ⟨areaIndex (3,4,6),true,(68829/500000)⟩,
    ⟨areaIndex (1,4,7),true,(15691/100000)⟩,
    ⟨areaIndex (0,2,8),true,(13977/62500)⟩,
    ⟨areaIndex (1,3,9),true,(153/1250)⟩,
    ⟨areaIndex (3,4,5),true,(130957/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[252,
    204,
    249,
    253,
    27,
    15,
    230],⟨areaIndex (1,6,9),true,(122119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[166,
    204,
    249,
    254,
    275,
    21,
    26],⟨areaIndex (1,2,6),true,(126181/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[241,
    213,
    232,
    8,
    240,
    9,
    211],⟨areaIndex (4,5,9),true,(126493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[224,
    209,
    214,
    223,
    276,
    275,
    16],⟨areaIndex (0,1,9),true,(7469/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[225,
    210,
    215,
    224,
    272,
    271,
    9],⟨areaIndex (0,2,9),true,(81509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[222,
    207,
    216,
    221,
    250,
    25,
    14],⟨areaIndex (1,2,9),true,(133837/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[265,
    268,
    9],⟨areaIndex (0,3,4),true,(161829/500000)⟩⟩,
    .regular ⟨.polynomial 18,[253,
    17,
    218],⟨areaIndex (0,3,8),true,(8739/25000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,8),true,(8739/25000)⟩,
    ⟨areaIndex (0,3,4),true,(161829/500000)⟩,
    ⟨areaIndex (1,2,9),true,(133837/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(81509/500000)⟩,
    ⟨areaIndex (0,1,9),true,(7469/50000)⟩,
    ⟨areaIndex (4,5,9),true,(126493/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126181/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(122119/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 19,[267,
    258,
    10],⟨areaIndex (0,4,7),true,(62083/200000)⟩⟩,
    .regular ⟨.polynomial 21,[268,
    257,
    10],⟨areaIndex (0,4,9),true,(6393/20000)⟩⟩,
    .regular ⟨.polynomial 22,[244,
    8,
    234],⟨areaIndex (1,2,5),true,(312181/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[245,
    11,
    230],⟨areaIndex (1,3,5),true,(327231/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[242,
    18,
    223],⟨areaIndex (1,3,8),true,(771/2500)⟩⟩,
    .regular ⟨.polynomial 26,[247,
    25,
    217],⟨areaIndex (1,5,8),true,(19021/62500)⟩⟩,
    .regular ⟨.polynomial 27,[248,
    13,
    217],⟨areaIndex (1,5,9),true,(308119/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[288,
    104,
    287,
    7,
    279],⟨areaIndex (0,1,8),true,(162007/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,8),true,(162007/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(308119/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(19021/62500)⟩,
    ⟨areaIndex (1,3,8),true,(771/2500)⟩,
    ⟨areaIndex (1,3,5),true,(327231/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312181/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(6393/20000)⟩,
    ⟨areaIndex (0,4,7),true,(62083/200000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 29,[11,
    236,
    6,
    243,
    186],⟨areaIndex (2,4,9),true,(12661/125000)⟩⟩,
    .regular ⟨.polynomial 3,[7,
    228,
    263,
    237,
    215],⟨areaIndex (0,3,9),true,(16361/100000)⟩⟩,
    .regular ⟨.polynomial 4,[263,
    4,
    7,
    5,
    259],⟨areaIndex (1,2,8),true,(5199/40000)⟩⟩,
    .regular ⟨.polynomial 5,[7,
    241,
    6,
    26,
    236],⟨areaIndex (1,3,4),true,(225757/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    229,
    258,
    242,
    255],⟨areaIndex (3,4,5),true,(65479/500000)⟩⟩,
    .regular ⟨.polynomial 30,[259,
    210,
    25,
    230,
    256],⟨areaIndex (4,5,7),true,(1117/10000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [14,
    250] ⟨areaIndex (0,2,8),true,(223719/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[289,
    247,
    276,
    288,
    16,
    205,
    2],⟨areaIndex (3,4,6),true,(137659/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,6),true,(137659/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(223719/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(1117/10000)⟩,
    ⟨areaIndex (3,4,5),true,(65479/500000)⟩,
    ⟨areaIndex (1,3,4),true,(225757/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(5199/40000)⟩,
    ⟨areaIndex (0,3,9),true,(16361/100000)⟩,
    ⟨areaIndex (2,4,9),true,(12661/125000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[290,
    248,
    277,
    289,
    14,
    7,
    21],⟨areaIndex (4,6,9),true,(26739/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[277,
    229,
    274,
    278,
    298,
    13,
    12],⟨areaIndex (1,3,6),true,(141233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[278,
    230,
    275,
    279,
    22,
    11,
    256],⟨areaIndex (1,6,9),true,(30531/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[192,
    230,
    275,
    280,
    301,
    16,
    21],⟨areaIndex (1,2,6),true,(126183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[249,
    234,
    239,
    248,
    301,
    300,
    12],⟨areaIndex (0,1,9),true,(14939/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[250,
    235,
    240,
    249,
    297,
    296,
    6],⟨areaIndex (0,2,9),true,(163037/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[247,
    232,
    241,
    246,
    275,
    19,
    11],⟨areaIndex (1,2,9),true,(1673/12500)⟩⟩,
    .regular ⟨.polynomial 31,[290,
    293,
    7],⟨areaIndex (0,3,4),true,(323659/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,4),true,(323659/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(1673/12500)⟩,
    ⟨areaIndex (0,2,9),true,(163037/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(14939/100000)⟩,
    ⟨areaIndex (1,2,6),true,(126183/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(30531/250000)⟩,
    ⟨areaIndex (1,3,6),true,(141233/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(26739/200000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 18,[278,
    14,
    243],⟨areaIndex (0,3,8),true,(34961/100000)⟩⟩,
    .regular ⟨.polynomial 21,[292,
    281,
    8],⟨areaIndex (0,4,9),true,(63939/200000)⟩⟩,
    .regular ⟨.polynomial 22,[268,
    6,
    258],⟨areaIndex (1,2,5),true,(312183/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[269,
    9,
    254],⟨areaIndex (1,3,5),true,(327233/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[270,
    9,
    239],⟨areaIndex (1,5,9),true,(77031/250000)⟩⟩,
    .regular ⟨.polynomial 29,[7,
    257,
    3,
    264,
    207],⟨areaIndex (2,4,9),true,(101301/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    249,
    284,
    258,
    236],⟨areaIndex (0,3,9),true,(40907/250000)⟩⟩,
    .regular ⟨.polynomial 7,[2,
    250,
    269,
    255,
    205],⟨areaIndex (1,3,9),true,(61203/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,3,9),true,(61203/500000)⟩,
    ⟨areaIndex (0,3,9),true,(40907/250000)⟩,
    ⟨areaIndex (2,4,9),true,(101301/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(77031/250000)⟩,
    ⟨areaIndex (1,3,5),true,(327233/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312183/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(63939/200000)⟩,
    ⟨areaIndex (0,3,8),true,(34961/100000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [7,
    268] ⟨areaIndex (0,2,8),true,(223751/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[307,
    265,
    294,
    306,
    7,
    3,
    38],⟨areaIndex (4,6,9),true,(13371/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[294,
    246,
    291,
    295,
    13,
    5,
    272],⟨areaIndex (1,6,9),true,(61063/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[208,
    246,
    291,
    296,
    317,
    8,
    12],⟨areaIndex (1,2,6),true,(15773/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[265,
    250,
    255,
    264,
    312,
    311,
    3],⟨areaIndex (0,2,9),true,(40761/250000)⟩⟩,
    .regular ⟨.polynomial 18,[291,
    6,
    256],⟨areaIndex (0,3,8),true,(87407/250000)⟩⟩,
    .regular ⟨.polynomial 21,[305,
    294,
    4],⟨areaIndex (0,4,9),true,(31971/100000)⟩⟩,
    .regular ⟨.polynomial 22,[281,
    3,
    271],⟨areaIndex (1,2,5),true,(39023/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,2,5),true,(39023/125000)⟩,
    ⟨areaIndex (0,4,9),true,(31971/100000)⟩,
    ⟨areaIndex (0,3,8),true,(87407/250000)⟩,
    ⟨areaIndex (0,2,9),true,(40761/250000)⟩,
    ⟨areaIndex (1,2,6),true,(15773/125000)⟩,
    ⟨areaIndex (1,6,9),true,(61063/500000)⟩,
    ⟨areaIndex (4,6,9),true,(13371/100000)⟩,
    ⟨areaIndex (0,2,8),true,(223751/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 24,[278,
    8,
    259],⟨areaIndex (1,3,8),true,(154203/500000)⟩⟩,
    .regular ⟨.polynomial 27,[283,
    6,
    252],⟨areaIndex (1,5,9),true,(154063/500000)⟩⟩,
    .regular ⟨.polynomial 29,[5,
    270,
    3,
    277,
    220],⟨areaIndex (2,4,9),true,(50653/500000)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    262,
    297,
    271,
    249],⟨areaIndex (0,3,9),true,(81817/500000)⟩⟩,
    .regular ⟨.polynomial 33,[297,
    266,
    3,
    281,
    280],⟨areaIndex (1,3,7),true,(50683/500000)⟩⟩,
    .regular ⟨.polynomial 34,[17,
    267,
    0,
    271,
    292],⟨areaIndex (3,5,7),true,(94417/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,3,8),areaIndex (2,3,8),areaIndex (0,2,8),(1023/1000)⟩ [8,
    282] ⟨areaIndex (0,2,8),true,(223763/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[321,
    279,
    308,
    320,
    8,
    4,
    52],⟨areaIndex (4,6,9),true,(33429/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,6,9),true,(33429/250000)⟩,
    ⟨areaIndex (0,2,8),true,(223763/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(94417/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(50683/500000)⟩,
    ⟨areaIndex (0,3,9),true,(81817/500000)⟩,
    ⟨areaIndex (2,4,9),true,(50653/500000)⟩,
    ⟨areaIndex (1,5,9),true,(154063/500000)⟩,
    ⟨areaIndex (1,3,8),true,(154203/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[308,
    260,
    305,
    309,
    329,
    20,
    7],⟨areaIndex (1,3,6),true,(70617/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[278,
    263,
    268,
    277,
    325,
    324,
    2],⟨areaIndex (0,2,9),true,(163047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[279,
    264,
    269,
    278,
    4,
    36,
    246],⟨areaIndex (5,7,9),true,(132611/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[276,
    261,
    270,
    275,
    6,
    76,
    249],⟨areaIndex (1,7,9),true,(15993/100000)⟩⟩,
    .regular ⟨.polynomial 18,[306,
    8,
    271],⟨areaIndex (0,3,8),true,(174817/500000)⟩⟩,
    .regular ⟨.polynomial 21,[320,
    309,
    5],⟨areaIndex (0,4,9),true,(79929/250000)⟩⟩,
    .regular ⟨.polynomial 23,[296,
    5,
    281],⟨areaIndex (1,3,5),true,(163617/500000)⟩⟩,
    .regular ⟨.polynomial 2,[336,
    152,
    335,
    2,
    327],⟨areaIndex (0,1,8),true,(162033/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,1,8),true,(162033/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(163617/500000)⟩,
    ⟨areaIndex (0,4,9),true,(79929/250000)⟩,
    ⟨areaIndex (0,3,8),true,(174817/500000)⟩,
    ⟨areaIndex (1,7,9),true,(15993/100000)⟩,
    ⟨areaIndex (5,7,9),true,(132611/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(163047/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(70617/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 35,[0,
    286,
    153,
    15,
    324],⟨areaIndex (1,4,8),true,(55601/250000)⟩⟩,
    .regular ⟨.polynomial 29,[7,
    285,
    3,
    292,
    235],⟨areaIndex (2,4,9),true,(25327/250000)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    277,
    312,
    286,
    264],⟨areaIndex (0,3,9),true,(40909/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[338,
    303,
    326,
    337,
    0,
    27,
    287],⟨areaIndex (3,6,9),true,(56727/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[334,
    292,
    321,
    333,
    6,
    2,
    65],⟨areaIndex (4,6,9),true,(66859/500000)⟩⟩,
    .regular ⟨.polynomial 18,[315,
    2,
    280],⟨areaIndex (0,3,8),true,(87409/250000)⟩⟩,
    .regular ⟨.polynomial 21,[329,
    318,
    1],⟨areaIndex (0,4,9),true,(159859/500000)⟩⟩,
    .regular ⟨.polynomial 28,[282,
    3,
    271],⟨areaIndex (3,6,8),true,(149727/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,6,8),true,(149727/500000)⟩,
    ⟨areaIndex (0,4,9),true,(159859/500000)⟩,
    ⟨areaIndex (0,3,8),true,(87409/250000)⟩,
    ⟨areaIndex (4,6,9),true,(66859/500000)⟩,
    ⟨areaIndex (3,6,9),true,(56727/500000)⟩,
    ⟨areaIndex (0,3,9),true,(40909/250000)⟩,
    ⟨areaIndex (2,4,9),true,(25327/250000)⟩,
    ⟨areaIndex (1,4,8),true,(55601/250000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 2,[345,
    161,
    344,
    2,
    336],⟨areaIndex (0,1,8),true,(81017/500000)⟩⟩,
    .regular ⟨.polynomial 32,[0,
    1,
    322,
    24,
    333],⟨areaIndex (1,6,8),true,(23677/200000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    285,
    320,
    294,
    272],⟨areaIndex (0,3,9),true,(163637/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[321,
    0,
    286],⟨areaIndex (0,3,8),true,(349637/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[310,
    2,
    280],⟨areaIndex (1,5,8),true,(60877/200000)⟩⟩,
    .regular ⟨.polynomial 36,[345,
    291,
    1,
    306,
    305],⟨areaIndex (0,3,7),true,(55889/500000)⟩⟩,
    .support 37 ⟨areaIndex (0,3,8),areaIndex (3,7,8),areaIndex (0,7,8),(1023/1000)⟩ [2,
    291] ⟨areaIndex (0,7,8),true,(141231/500000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[300,
    285,
    290,
    299,
    1,
    70,
    0],⟨areaIndex (0,7,9),true,(193447/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,7,9),true,(193447/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(141231/500000)⟩,
    ⟨areaIndex (0,3,7),true,(55889/500000)⟩,
    ⟨areaIndex (1,5,8),true,(60877/200000)⟩,
    ⟨areaIndex (0,3,8),true,(349637/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(163637/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(23677/200000)⟩,
    ⟨areaIndex (0,1,8),true,(81017/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 38,[9,
    292,
    0,
    300,
    250],⟨areaIndex (4,7,9),true,(13461/125000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,7,9),true,(13461/125000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def bounds : List Endpoint := state35

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage73Coordinates.final_holds S ht hg
  have hs := Context25.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed74 S ht hg hbox hs,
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
  exact h36

theorem bound193 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (3,7,8),false,(49136329381/250000000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound250 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound328 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound331 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound333 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound347 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,3,9),false,(110793/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound364 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound366 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound510 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,4,8),true,(3237/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound638 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,5,7),true,(160099/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound678 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (4,5,9),true,(126493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound689 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,4,7),true,(62083/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound707 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (3,4,5),true,(65479/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound739 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,3,4),true,(323659/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound759 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,3,9),true,(61203/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound784 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,2,5),true,(39023/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound785 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,3,8),true,(154203/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound787 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,5,9),true,(154063/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound797 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,3,7),true,(50683/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound798 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (3,5,7),true,(94417/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound816 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (5,7,9),true,(132611/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,7,9),true,(15993/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound821 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,3,5),true,(163617/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound825 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,4,8),true,(55601/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound839 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (4,6,9),true,(66859/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound844 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,4,9),true,(159859/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound854 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,3,8),true,(349637/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound855 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (1,5,8),true,(60877/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound856 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,3,7),true,(55889/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound858 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (0,7,9),true,(193447/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound859 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) :
    (⟨areaIndex (4,7,9),true,(13461/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage73Areas
