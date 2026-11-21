module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage97Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage100Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 100 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage100Areas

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
local notation "facts" => Context37.facts

theorem previous97 (hg : AllHold (SFact.Holds W) Context37.given) :
    AllHold (SFact.Holds W) Context34.given := by
  have hn : Context34.given.all (Context37.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(133287742713/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (133287742713/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(157733652137/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (157733652137/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(5449352971/8000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (5449352971/8000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(154451/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound24 S ht (previous97 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(155333/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound86 S ht (previous97 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(24777/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound118 S ht (previous97 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(158941/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound136 S ht (previous97 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(13243/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound160 S ht (previous97 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(24867/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound196 S ht (previous97 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage100Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage97Areas.bound202 S ht (previous97 hg)

def seeds : List Endpoint := [⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,6,7),true,(24867/250000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(13243/125000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(158941/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(24777/200000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(155333/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(154451/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),false,(5449352971/8000000000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),false,(157733652137/250000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(133287742713/200000000000)⟩]

def relation0 : Relation := .fan (1,3,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,4,7) 6
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,3,4,7⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def terms3 : SignedPoly := [((1),[(1,3,4),
    (0,1,3)]),
    ((-1023/1000),[(1,3,4)]),
    ((1023/1000),[(0,3,4)])]
def clause3 : Clause := [(terms3.index facts).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation4 : Relation := .affine (0,2,5,6)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,2,6,7)
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,3,4,6)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .affine (1,3,5,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (1,4,6,7)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨2,0,4,5,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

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
    clause10]

def steps0 : List Step := [.regular ⟨.polynomial 0,[17,
    6,
    16],⟨areaIndex (1,3,4),true,(36493/125000)⟩⟩,
    .regular ⟨.polynomial 1,[17,
    2,
    15],⟨areaIndex (1,4,7),true,(71367/250000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    14,
    31,
    15,
    36],⟨areaIndex (2,4,7),true,(1473/15625)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [2,
    42] ⟨areaIndex (0,3,4),true,(20351/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[43,
    21,
    30,
    41,
    33,
    23,
    16],⟨areaIndex (2,6,7),true,(15391/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[41,
    19,
    28,
    42,
    1,
    4,
    10],⟨areaIndex (3,4,6),true,(61807/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[42,
    20,
    29,
    43,
    33,
    24,
    9],⟨areaIndex (3,5,6),true,(31271/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[29,
    16,
    23,
    27,
    45,
    38,
    31],⟨areaIndex (0,5,6),true,(23357/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,5,6),true,(23357/200000)⟩,
    ⟨areaIndex (3,5,6),true,(31271/250000)⟩,
    ⟨areaIndex (3,4,6),true,(61807/500000)⟩,
    ⟨areaIndex (2,6,7),true,(15391/125000)⟩,
    ⟨areaIndex (0,3,4),true,(20351/200000)⟩,
    ⟨areaIndex (2,4,7),true,(1473/15625)⟩,
    ⟨areaIndex (1,4,7),true,(71367/250000)⟩,
    ⟨areaIndex (1,3,4),true,(36493/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[29,
    15,
    23,
    28,
    6,
    5,
    10],⟨areaIndex (4,6,7),true,(4711/40000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    39,
    16],⟨areaIndex (0,2,5),true,(60557/200000)⟩⟩,
    .regular ⟨.polynomial 5,[40,
    33,
    5],⟨areaIndex (0,2,7),true,(38641/125000)⟩⟩,
    .regular ⟨.polynomial 6,[27,
    28,
    5],⟨areaIndex (1,3,4),true,(154807/500000)⟩⟩,
    .regular ⟨.polynomial 7,[27,
    29,
    5],⟨areaIndex (1,3,5),true,(77771/250000)⟩⟩,
    .regular ⟨.polynomial 8,[29,
    27,
    4],⟨areaIndex (1,4,7),true,(12151/40000)⟩⟩,
    .regular ⟨.polynomial 2,[47,
    26,
    3,
    27,
    48],⟨areaIndex (2,4,7),true,(94313/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[50,
    19,
    11,
    26,
    40],⟨areaIndex (2,3,4),true,(62057/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,4),true,(62057/500000)⟩,
    ⟨areaIndex (2,4,7),true,(94313/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(12151/40000)⟩,
    ⟨areaIndex (1,3,5),true,(77771/250000)⟩,
    ⟨areaIndex (1,3,4),true,(154807/500000)⟩,
    ⟨areaIndex (0,2,7),true,(38641/125000)⟩,
    ⟨areaIndex (0,2,5),true,(60557/200000)⟩,
    ⟨areaIndex (4,6,7),true,(4711/40000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [4,
    55] ⟨areaIndex (0,3,4),true,(53957/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[56,
    34,
    43,
    54,
    6,
    36,
    29],⟨areaIndex (2,6,7),true,(3079/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[54,
    32,
    41,
    55,
    1,
    6,
    23],⟨areaIndex (3,4,6),true,(127127/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[55,
    33,
    42,
    56,
    46,
    6,
    22],⟨areaIndex (3,5,6),true,(25029/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[42,
    29,
    36,
    40,
    58,
    10,
    44],⟨areaIndex (0,5,6),true,(119827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[42,
    28,
    36,
    41,
    7,
    6,
    23],⟨areaIndex (4,6,7),true,(60061/500000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    52,
    29],⟨areaIndex (0,2,5),true,(305827/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[53,
    46,
    5],⟨areaIndex (0,2,7),true,(7729/25000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,7),true,(7729/25000)⟩,
    ⟨areaIndex (0,2,5),true,(305827/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(60061/500000)⟩,
    ⟨areaIndex (0,5,6),true,(119827/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(25029/200000)⟩,
    ⟨areaIndex (3,4,6),true,(127127/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(3079/25000)⟩,
    ⟨areaIndex (0,3,4),true,(53957/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 6,[40,
    41,
    5],⟨areaIndex (1,3,4),true,(313127/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[40,
    42,
    5],⟨areaIndex (1,3,5),true,(62229/200000)⟩⟩,
    .regular ⟨.polynomial 8,[42,
    40,
    4],⟨areaIndex (1,4,7),true,(153061/500000)⟩⟩,
    .regular ⟨.polynomial 2,[60,
    39,
    3,
    11,
    61],⟨areaIndex (2,4,7),true,(94423/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[63,
    32,
    11,
    39,
    53],⟨areaIndex (2,3,4),true,(1952/15625)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [4,
    68] ⟨areaIndex (0,3,4),true,(54569/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[69,
    47,
    56,
    67,
    6,
    49,
    42],⟨areaIndex (2,6,7),true,(30791/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[67,
    45,
    54,
    68,
    1,
    6,
    36],⟨areaIndex (3,4,6),true,(5113/40000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6),true,(5113/40000)⟩,
    ⟨areaIndex (2,6,7),true,(30791/250000)⟩,
    ⟨areaIndex (0,3,4),true,(54569/500000)⟩,
    ⟨areaIndex (2,3,4),true,(1952/15625)⟩,
    ⟨areaIndex (2,4,7),true,(94423/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(153061/500000)⟩,
    ⟨areaIndex (1,3,5),true,(62229/200000)⟩,
    ⟨areaIndex (1,3,4),true,(313127/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[68,
    46,
    55,
    69,
    59,
    6,
    35],⟨areaIndex (3,5,6),true,(62577/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[55,
    42,
    49,
    53,
    71,
    10,
    57],⟨areaIndex (0,5,6),true,(15027/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[55,
    41,
    49,
    54,
    7,
    6,
    36],⟨areaIndex (4,6,7),true,(30109/250000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    65,
    42],⟨areaIndex (0,2,5),true,(38277/125000)⟩⟩,
    .regular ⟨.polynomial 5,[66,
    59,
    5],⟨areaIndex (0,2,7),true,(77291/250000)⟩⟩,
    .regular ⟨.polynomial 6,[53,
    54,
    5],⟨areaIndex (1,3,4),true,(12553/40000)⟩⟩,
    .regular ⟨.polynomial 7,[53,
    55,
    5],⟨areaIndex (1,3,5),true,(155577/500000)⟩⟩,
    .regular ⟨.polynomial 8,[55,
    53,
    4],⟨areaIndex (1,4,7),true,(76609/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,4,7),true,(76609/250000)⟩,
    ⟨areaIndex (1,3,5),true,(155577/500000)⟩,
    ⟨areaIndex (1,3,4),true,(12553/40000)⟩,
    ⟨areaIndex (0,2,7),true,(77291/250000)⟩,
    ⟨areaIndex (0,2,5),true,(38277/125000)⟩,
    ⟨areaIndex (4,6,7),true,(30109/250000)⟩,
    ⟨areaIndex (0,5,6),true,(15027/125000)⟩,
    ⟨areaIndex (3,5,6),true,(62577/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 2,[73,
    52,
    3,
    11,
    74],⟨areaIndex (2,4,7),true,(94793/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[76,
    45,
    11,
    52,
    66],⟨areaIndex (2,3,4),true,(12509/100000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [4,
    81] ⟨areaIndex (0,3,4),true,(54691/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[82,
    60,
    69,
    80,
    6,
    62,
    55],⟨areaIndex (2,6,7),true,(24633/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[80,
    58,
    67,
    81,
    1,
    6,
    49],⟨areaIndex (3,4,6),true,(31991/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[81,
    59,
    68,
    82,
    72,
    6,
    48],⟨areaIndex (3,5,6),true,(25031/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[68,
    55,
    62,
    66,
    84,
    10,
    70],⟨areaIndex (0,5,6),true,(60133/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[68,
    54,
    62,
    67,
    7,
    6,
    49],⟨areaIndex (4,6,7),true,(120523/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,7),true,(120523/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(60133/500000)⟩,
    ⟨areaIndex (3,5,6),true,(25031/200000)⟩,
    ⟨areaIndex (3,4,6),true,(31991/250000)⟩,
    ⟨areaIndex (2,6,7),true,(24633/200000)⟩,
    ⟨areaIndex (0,3,4),true,(54691/500000)⟩,
    ⟨areaIndex (2,3,4),true,(12509/100000)⟩,
    ⟨areaIndex (2,4,7),true,(94793/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 4,[1,
    78,
    55],⟨areaIndex (0,2,5),true,(153133/500000)⟩⟩,
    .regular ⟨.polynomial 5,[79,
    72,
    5],⟨areaIndex (0,2,7),true,(61833/200000)⟩⟩,
    .regular ⟨.polynomial 6,[66,
    67,
    5],⟨areaIndex (1,3,4),true,(78491/250000)⟩⟩,
    .regular ⟨.polynomial 7,[66,
    68,
    5],⟨areaIndex (1,3,5),true,(62231/200000)⟩⟩,
    .regular ⟨.polynomial 8,[68,
    66,
    4],⟨areaIndex (1,4,7),true,(306523/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[86,
    65,
    3,
    11,
    87],⟨areaIndex (2,4,7),true,(47433/500000)⟩⟩,
    .regular ⟨.polynomial 9,[89,
    58,
    11,
    65,
    79],⟨areaIndex (2,3,4),true,(62561/500000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [4,
    94] ⟨areaIndex (0,3,4),true,(10943/100000)⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,4),true,(10943/100000)⟩,
    ⟨areaIndex (2,3,4),true,(62561/500000)⟩,
    ⟨areaIndex (2,4,7),true,(47433/500000)⟩,
    ⟨areaIndex (1,4,7),true,(306523/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(62231/200000)⟩,
    ⟨areaIndex (1,3,4),true,(78491/250000)⟩,
    ⟨areaIndex (0,2,7),true,(61833/200000)⟩,
    ⟨areaIndex (0,2,5),true,(153133/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[92,
    70,
    79,
    93,
    0,
    5,
    61],⟨areaIndex (3,4,6),true,(127991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[93,
    71,
    80,
    94,
    84,
    5,
    60],⟨areaIndex (3,5,6),true,(31289/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[80,
    67,
    74,
    78,
    96,
    9,
    82],⟨areaIndex (0,5,6),true,(7517/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[80,
    66,
    74,
    79,
    6,
    5,
    61],⟨areaIndex (4,6,7),true,(3767/31250)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    90,
    67],⟨areaIndex (0,2,5),true,(9571/31250)⟩⟩,
    .regular ⟨.polynomial 6,[77,
    78,
    4],⟨areaIndex (1,3,4),true,(313991/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[77,
    79,
    4],⟨areaIndex (1,3,5),true,(77789/250000)⟩⟩,
    .regular ⟨.polynomial 8,[79,
    77,
    3],⟨areaIndex (1,4,7),true,(19159/62500)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,4,7),true,(19159/62500)⟩,
    ⟨areaIndex (1,3,5),true,(77789/250000)⟩,
    ⟨areaIndex (1,3,4),true,(313991/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(9571/31250)⟩,
    ⟨areaIndex (4,6,7),true,(3767/31250)⟩,
    ⟨areaIndex (0,5,6),true,(7517/62500)⟩,
    ⟨areaIndex (3,5,6),true,(31289/250000)⟩,
    ⟨areaIndex (3,4,6),true,(127991/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 2,[97,
    76,
    14,
    9,
    98],⟨areaIndex (2,4,7),true,(94881/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[100,
    69,
    9,
    76,
    90],⟨areaIndex (2,3,4),true,(15641/125000)⟩⟩,
    .regular ⟨.polynomial 10,[5,
    74,
    94,
    76,
    98],⟨areaIndex (2,5,8),true,(93989/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [5,
    106] ⟨areaIndex (0,3,4),true,(109439/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[104,
    82,
    91,
    105,
    0,
    6,
    73],⟨areaIndex (3,4,6),true,(127997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[91,
    78,
    85,
    89,
    107,
    8,
    93],⟨areaIndex (0,5,6),true,(120273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[91,
    77,
    85,
    90,
    6,
    5,
    72],⟨areaIndex (4,6,7),true,(30137/250000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    101,
    78],⟨areaIndex (0,2,5),true,(306273/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(30137/250000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(127997/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(109439/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(93989/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(15641/125000)⟩,
    ⟨areaIndex (2,4,7),true,(94881/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 6,[88,
    89,
    3],⟨areaIndex (1,3,4),true,(313997/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[89,
    87,
    2],⟨areaIndex (1,4,7),true,(76637/250000)⟩⟩,
    .regular ⟨.polynomial 2,[107,
    86,
    24,
    8,
    108],⟨areaIndex (2,4,7),true,(23721/250000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [2,
    114] ⟨areaIndex (0,3,4),true,(54721/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[112,
    90,
    99,
    113,
    0,
    3,
    81],⟨areaIndex (3,4,6),true,(63999/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[98,
    84,
    92,
    97,
    3,
    2,
    79],⟨areaIndex (4,6,7),true,(120549/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[94,
    95,
    1],⟨areaIndex (1,3,4),true,(156999/500000)⟩⟩,
    .regular ⟨.polynomial 8,[95,
    93,
    1],⟨areaIndex (1,4,7),true,(306549/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,4,7),true,(306549/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(156999/500000)⟩,
    ⟨areaIndex (4,6,7),true,(120549/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(63999/500000)⟩,
    ⟨areaIndex (0,3,4),true,(54721/500000)⟩,
    ⟨areaIndex (2,4,7),true,(23721/250000)⟩,
    ⟨areaIndex (1,4,7),true,(76637/250000)⟩,
    ⟨areaIndex (1,3,4),true,(313997/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 9,[115,
    84,
    4,
    91,
    105],⟨areaIndex (2,3,4),true,(12513/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,4),true,(12513/100000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def bounds : List Endpoint := state10

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage100Coordinates.final_holds S ht hg
  have hs := Context37.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed39 S ht hg hbox hs,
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
  exact h11

theorem bound138 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (2,4,8),true,(158941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound204 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,2,7),true,(61833/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound407 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,3,5),true,(77789/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound412 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (2,5,8),true,(93989/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound424 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound430 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound447 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,3,4),true,(156999/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound448 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,4,7),true,(306549/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound449 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (2,3,4),true,(12513/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage100Areas
