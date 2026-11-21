module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage100Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage101Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 101 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage101Areas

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

theorem previous100 (hg : AllHold (SFact.Holds W) Context37.given) :
    AllHold (SFact.Holds W) Context37.given := by
  have hn : Context37.given.all (Context37.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(65795414809/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (65795414809/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(19278818569/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (19278818569/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),false,(2714253803/4000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,3) true false [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])] (2714253803/4000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound430 S ht (previous100 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(61833/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound376 S ht (previous100 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound424 S ht (previous100 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(156999/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound447 S ht (previous100 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(77789/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound407 S ht (previous100 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(306549/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound448 S ht (previous100 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(12513/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound449 S ht (previous100 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),false,(47337356429/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,4) true false [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])] (47337356429/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),false,(65331323/97656250)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,7) false false [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2])] (65331323/97656250)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(158941/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound138 S ht (previous100 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(93989/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound412 S ht (previous100 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound204 S ht (previous100 hg)

def seeds : List Endpoint := [⟨areaIndex (4,7,8),true,(48839/250000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(93989/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(158941/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(65331323/97656250)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),false,(47337356429/62500000000)⟩,
    ⟨areaIndex (2,3,4),true,(12513/100000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),true,(306549/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(77789/250000)⟩,
    ⟨areaIndex (1,3,4),false,(223341/250000)⟩,
    ⟨areaIndex (1,3,4),true,(156999/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(61833/200000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),false,(2714253803/4000000000)⟩,
    ⟨areaIndex (0,2,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),false,(19278818569/31250000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(65795414809/100000000000)⟩]

def relation0 : Relation := .plucker ⟨2,0,3,4,7⟩
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def terms1 : SignedPoly := [((1),[(1,3,4),
    (0,1,3)]),
    ((-1023/1000),[(1,3,4)]),
    ((1023/1000),[(0,3,4)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation2 : Relation := .affine (0,2,6,7)
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,4,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (1,3,5,6)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,4,6,7)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def terms9 : SignedPoly := [((-1),[(1,4,7),
    (0,1,7)]),
    ((1023/1000),[(1,4,7)]),
    ((-1023/1000),[(0,4,7)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .plucker ⟨7,0,2,4,8⟩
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[43,
    15,
    39,
    18,
    44],⟨areaIndex (2,4,7),true,(95249/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [28,
    49] ⟨areaIndex (0,3,4),true,(56023/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[50,
    26,
    39,
    49,
    41,
    30,
    17],⟨areaIndex (2,6,7),true,(61777/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[49,
    22,
    34,
    50,
    1,
    30,
    9],⟨areaIndex (3,4,6),true,(64593/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[50,
    23,
    35,
    51,
    42,
    29,
    7],⟨areaIndex (3,5,6),true,(62943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,3),6,4,8,true⟩,[49,
    21,
    42,
    45,
    39,
    16,
    9],⟨areaIndex (4,6,8),true,(127529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[36,
    16,
    26,
    35,
    27,
    5,
    7],⟨areaIndex (4,6,7),true,(30149/250000)⟩⟩,
    .regular ⟨.polynomial 2,[47,
    38,
    4],⟨areaIndex (0,2,7),true,(154777/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,7),true,(154777/500000)⟩,
    ⟨areaIndex (4,6,7),true,(30149/250000)⟩,
    ⟨areaIndex (4,6,8),true,(127529/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(62943/500000)⟩,
    ⟨areaIndex (3,4,6),true,(64593/500000)⟩,
    ⟨areaIndex (2,6,7),true,(61777/500000)⟩,
    ⟨areaIndex (0,3,4),true,(56023/500000)⟩,
    ⟨areaIndex (2,4,7),true,(95249/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 3,[30,
    32,
    4],⟨areaIndex (1,3,4),true,(157593/500000)⟩⟩,
    .regular ⟨.polynomial 4,[29,
    33,
    4],⟨areaIndex (1,3,5),true,(155943/500000)⟩⟩,
    .regular ⟨.polynomial 5,[32,
    29,
    3],⟨areaIndex (1,4,7),true,(76649/250000)⟩⟩,
    .regular ⟨.polynomial 0,[54,
    26,
    3,
    29,
    55],⟨areaIndex (2,4,7),true,(95321/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[57,
    16,
    10,
    26,
    48],⟨areaIndex (2,3,4),true,(62737/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [4,
    61] ⟨areaIndex (0,3,4),true,(11247/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[62,
    38,
    51,
    61,
    6,
    42,
    29],⟨areaIndex (2,6,7),true,(123609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[61,
    34,
    46,
    62,
    1,
    6,
    21],⟨areaIndex (3,4,6),true,(129429/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6),true,(129429/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(123609/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(11247/100000)⟩,
    ⟨areaIndex (2,3,4),true,(62737/500000)⟩,
    ⟨areaIndex (2,4,7),true,(95321/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(76649/250000)⟩,
    ⟨areaIndex (1,3,5),true,(155943/500000)⟩,
    ⟨areaIndex (1,3,4),true,(157593/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[62,
    35,
    47,
    63,
    54,
    6,
    19],⟨areaIndex (3,5,6),true,(31499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[47,
    27,
    37,
    46,
    6,
    5,
    18],⟨areaIndex (4,6,7),true,(120611/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[58,
    49,
    3],⟨areaIndex (0,2,7),true,(309609/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[41,
    43,
    3],⟨areaIndex (1,3,4),true,(315429/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[40,
    44,
    3],⟨areaIndex (1,3,5),true,(77999/250000)⟩⟩,
    .regular ⟨.polynomial 5,[43,
    40,
    3],⟨areaIndex (1,4,7),true,(306611/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[65,
    37,
    3,
    9,
    66],⟨areaIndex (2,4,7),true,(1492/15625)⟩⟩,
    .regular ⟨.polynomial 6,[68,
    27,
    9,
    37,
    59],⟨areaIndex (2,3,4),true,(12553/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,4),true,(12553/100000)⟩,
    ⟨areaIndex (2,4,7),true,(1492/15625)⟩,
    ⟨areaIndex (1,4,7),true,(306611/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(77999/250000)⟩,
    ⟨areaIndex (1,3,4),true,(315429/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(309609/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120611/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(31499/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 7,[4,
    26,
    47,
    28,
    29],⟨areaIndex (1,3,8),true,(19251/200000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [5,
    73] ⟨areaIndex (0,3,4),true,(112557/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[74,
    50,
    63,
    73,
    7,
    54,
    41],⟨areaIndex (2,6,7),true,(123617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[73,
    46,
    58,
    74,
    1,
    7,
    33],⟨areaIndex (3,4,6),true,(64739/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[74,
    47,
    59,
    75,
    66,
    7,
    31],⟨areaIndex (3,5,6),true,(126013/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[59,
    39,
    49,
    58,
    7,
    6,
    30],⟨areaIndex (4,6,7),true,(60317/500000)⟩⟩,
    .regular ⟨.polynomial 2,[70,
    61,
    3],⟨areaIndex (0,2,7),true,(309617/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    55,
    3],⟨areaIndex (1,3,4),true,(157739/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,4),true,(157739/500000)⟩,
    ⟨areaIndex (0,2,7),true,(309617/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(60317/500000)⟩,
    ⟨areaIndex (3,5,6),true,(126013/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(64739/500000)⟩,
    ⟨areaIndex (2,6,7),true,(123617/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(112557/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(19251/200000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 4,[52,
    56,
    3],⟨areaIndex (1,3,5),true,(312013/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[55,
    52,
    3],⟨areaIndex (1,4,7),true,(153317/500000)⟩⟩,
    .regular ⟨.polynomial 0,[77,
    49,
    3,
    10,
    78],⟨areaIndex (2,4,7),true,(19103/200000)⟩⟩,
    .regular ⟨.polynomial 6,[80,
    39,
    9,
    49,
    52],⟨areaIndex (0,3,8),true,(23319/200000)⟩⟩,
    .regular ⟨.polynomial 6,[81,
    40,
    10,
    50,
    72],⟨areaIndex (2,3,4),true,(62771/500000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    41,
    12,
    44,
    63],⟨areaIndex (3,5,8),true,(53731/500000)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    40,
    61,
    42,
    43],⟨areaIndex (1,3,8),true,(96263/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [7,
    87] ⟨areaIndex (0,3,4),true,(56287/500000)⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,4),true,(56287/500000)⟩,
    ⟨areaIndex (1,3,8),true,(96263/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(53731/500000)⟩,
    ⟨areaIndex (2,3,4),true,(62771/500000)⟩,
    ⟨areaIndex (0,3,8),true,(23319/200000)⟩,
    ⟨areaIndex (2,4,7),true,(19103/200000)⟩,
    ⟨areaIndex (1,4,7),true,(153317/500000)⟩,
    ⟨areaIndex (1,3,5),true,(312013/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[88,
    64,
    77,
    87,
    9,
    68,
    55],⟨areaIndex (2,6,7),true,(61809/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[87,
    60,
    72,
    88,
    1,
    9,
    47],⟨areaIndex (3,4,6),true,(8093/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[88,
    61,
    73,
    89,
    80,
    9,
    45],⟨areaIndex (3,5,6),true,(25203/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,3),6,5,8,true⟩,[87,
    59,
    80,
    83,
    75,
    52,
    5],⟨areaIndex (5,6,8),true,(95117/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,3,8,false⟩,[86,
    57,
    79,
    84,
    8,
    58,
    48],⟨areaIndex (3,6,8),true,(2351/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[75,
    55,
    65,
    74,
    11,
    10,
    46],⟨areaIndex (4,6,7),true,(120641/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[86,
    77,
    5],⟨areaIndex (0,2,7),true,(154809/500000)⟩⟩,
    .regular ⟨.polynomial 3,[69,
    71,
    5],⟨areaIndex (1,3,4),true,(9859/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,3,4),true,(9859/31250)⟩,
    ⟨areaIndex (0,2,7),true,(154809/500000)⟩,
    ⟨areaIndex (4,6,7),true,(120641/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(2351/20000)⟩,
    ⟨areaIndex (5,6,8),true,(95117/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(25203/200000)⟩,
    ⟨areaIndex (3,4,6),true,(8093/62500)⟩,
    ⟨areaIndex (2,6,7),true,(61809/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 4,[68,
    72,
    5],⟨areaIndex (1,3,5),true,(62403/200000)⟩⟩,
    .regular ⟨.polynomial 5,[71,
    68,
    3],⟨areaIndex (1,4,7),true,(306641/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[93,
    65,
    3,
    13,
    94],⟨areaIndex (2,4,7),true,(95521/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[2,
    55,
    12,
    58,
    77],⟨areaIndex (3,5,8),true,(13433/125000)⟩⟩,
    .regular ⟨.polynomial 7,[4,
    54,
    75,
    56,
    57],⟨areaIndex (1,3,8),true,(19253/200000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [5,
    101] ⟨areaIndex (0,3,4),true,(56289/500000)⟩,
    .support 9 ⟨areaIndex (1,4,7),areaIndex (0,1,7),areaIndex (0,4,7),(1023/1000)⟩ [4,
    100] ⟨areaIndex (0,4,7),true,(3043/25000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[101,
    74,
    86,
    102,
    1,
    7,
    61],⟨areaIndex (3,4,6),true,(129491/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6),true,(129491/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(3043/25000)⟩,
    ⟨areaIndex (0,3,4),true,(56289/500000)⟩,
    ⟨areaIndex (1,3,8),true,(19253/200000)⟩,
    ⟨areaIndex (3,5,8),true,(13433/125000)⟩,
    ⟨areaIndex (2,4,7),true,(95521/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(306641/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(62403/200000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[102,
    75,
    87,
    103,
    94,
    7,
    59],⟨areaIndex (3,5,6),true,(1969/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[87,
    67,
    77,
    86,
    7,
    6,
    58],⟨areaIndex (4,6,7),true,(60321/500000)⟩⟩,
    .regular ⟨.polynomial 3,[80,
    82,
    2],⟨areaIndex (1,3,4),true,(315491/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[79,
    83,
    2],⟨areaIndex (1,3,5),true,(19501/62500)⟩⟩,
    .regular ⟨.polynomial 5,[82,
    79,
    2],⟨areaIndex (1,4,7),true,(153321/500000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    61,
    6,
    69,
    73],⟨areaIndex (0,7,8),true,(53667/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [3,
    110] ⟨areaIndex (0,3,4),true,(112579/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,4),6,7,8,false⟩,[105,
    76,
    98,
    103,
    1,
    71,
    63],⟨areaIndex (6,7,8),true,(26667/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (6,7,8),true,(26667/250000)⟩,
    ⟨areaIndex (0,3,4),true,(112579/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(53667/500000)⟩,
    ⟨areaIndex (1,4,7),true,(153321/500000)⟩,
    ⟨areaIndex (1,3,5),true,(19501/62500)⟩,
    ⟨areaIndex (1,3,4),true,(315491/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(60321/500000)⟩,
    ⟨areaIndex (3,5,6),true,(1969/15625)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[94,
    74,
    84,
    93,
    3,
    13,
    65],⟨areaIndex (4,6,7),true,(120643/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[87,
    84,
    0],⟨areaIndex (1,4,7),true,(306643/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[111,
    70,
    3,
    80,
    102],⟨areaIndex (2,3,4),true,(25109/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,4),true,(25109/200000)⟩,
    ⟨areaIndex (1,4,7),true,(306643/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120643/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def bounds : List Endpoint := state8

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage101Coordinates.final_holds S ht hg
  have hs := Context37.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed48 S ht hg hbox hs,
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

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound204 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (4,7,8),true,(48839/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (4,6,8),true,(127529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound338 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (5,6,8),true,(95117/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound339 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (3,6,8),true,(2351/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,2,7),true,(154809/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (3,5,8),true,(13433/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound360 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,3,8),true,(19253/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound371 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,3,4),true,(315491/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound372 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,3,5),true,(19501/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (0,3,4),true,(112579/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (6,7,8),true,(26667/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound380 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (1,4,7),true,(306643/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context37.given) :
    (⟨areaIndex (2,3,4),true,(25109/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage101Areas
