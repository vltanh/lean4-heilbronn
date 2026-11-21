module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage140Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage142Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 142 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage142Areas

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
local notation "facts" => Context53.facts

theorem previous140 (hg : AllHold (SFact.Holds W) Context53.given) :
    AllHold (SFact.Holds W) Context51.given := by
  have hn : Context51.given.all (Context53.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound10 S ht (previous140 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(4143/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound14 S ht (previous140 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(11187/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound16 S ht (previous140 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound18 S ht (previous140 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(63389/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound20 S ht (previous140 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(3747432853/4000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (3747432853/4000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(94123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound30 S ht (previous140 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(62201/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound36 S ht (previous140 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(279909/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (279909/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(36313/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound38 S ht (previous140 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (140683831857/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(94361/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound46 S ht (previous140 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(622051/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound51 S ht (previous140 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(26189/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound52 S ht (previous140 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(63389/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound54 S ht (previous140 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(15729/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound58 S ht (previous140 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(22103/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound68 S ht (previous140 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(38401/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,9) true false [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12])] (38401/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(60931/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound76 S ht (previous140 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(23731/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound78 S ht (previous140 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound85 S ht (previous140 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound94 S ht (previous140 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (694294634193/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(12573/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound96 S ht (previous140 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(667652591067/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (667652591067/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(63220409003/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (63220409003/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(13889/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound114 S ht (previous140 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(34107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound122 S ht (previous140 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (20805713407/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (32049300591/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (440215175497/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),false,(34445769/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,5,6) true false [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5])] (34445769/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (2,5,8))).2

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(104221/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound156 S ht (previous140 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(18707/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound160 S ht (previous140 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(15507/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound190 S ht (previous140 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound199 S ht (previous140 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(64687/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound208 S ht (previous140 hg)

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(2175117999/3125000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (2175117999/3125000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(255019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound213 S ht (previous140 hg)

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed95 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound219 S ht (previous140 hg)

theorem seed96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(769203/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound223 S ht (previous140 hg)

theorem seed98 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(167/1600)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound224 S ht (previous140 hg)

theorem seed99 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(12623/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound228 S ht (previous140 hg)

theorem seed101 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound231 S ht (previous140 hg)

theorem seed103 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed104 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed105 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hbox : Box.Holds Stage142Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),false,(15143/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage140Areas.bound237 S ht (previous140 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),false,(15143/31250)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(141727/250000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(12623/125000)⟩,
    ⟨areaIndex (5,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (5,6,9),true,(167/1600)⟩,
    ⟨areaIndex (5,6,8),false,(769203/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,6,9),false,(255019/500000)⟩,
    ⟨areaIndex (4,6,8),false,(2175117999/3125000000)⟩,
    ⟨areaIndex (4,6,7),true,(64687/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(15507/100000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(287161633023/500000000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(18707/200000)⟩,
    ⟨areaIndex (2,5,9),true,(104221/1000000)⟩,
    ⟨areaIndex (2,5,8),false,(1)⟩,
    ⟨areaIndex (2,5,6),false,(34445769/100000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(440215175497/1000000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),false,(32049300591/125000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),false,(20805713407/25000000000)⟩,
    ⟨areaIndex (1,7,8),true,(34107/100000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(13889/100000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,6),false,(63220409003/125000000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(667652591067/1000000000000)⟩,
    ⟨areaIndex (1,3,9),true,(12573/40000)⟩,
    ⟨areaIndex (1,3,8),false,(694294634193/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(34107/100000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,3,5),true,(279/1000)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(23731/200000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(60931/200000)⟩,
    ⟨areaIndex (1,2,4),false,(727239/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(38401/50000)⟩,
    ⟨areaIndex (0,7,9),true,(22103/62500)⟩,
    ⟨areaIndex (0,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(15729/125000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,7),true,(63389/200000)⟩,
    ⟨areaIndex (0,5,6),true,(26189/200000)⟩,
    ⟨areaIndex (0,4,9),false,(622051/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(94361/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(140683831857/200000000000)⟩,
    ⟨areaIndex (0,3,8),true,(36313/200000)⟩,
    ⟨areaIndex (0,3,7),false,(279909/500000)⟩,
    ⟨areaIndex (0,3,7),true,(62201/200000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(94123/500000)⟩,
    ⟨areaIndex (0,2,8),false,(3747432853/4000000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(63389/200000)⟩,
    ⟨areaIndex (0,2,4),true,(34107/100000)⟩,
    ⟨areaIndex (0,2,3),true,(11187/40000)⟩,
    ⟨areaIndex (0,1,9),true,(4143/31250)⟩,
    ⟨areaIndex (0,1,7),true,(63161/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,5,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .fan (2,5,8) 9
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (3,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (5,6,8) 9
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .fan (5,7,8) 9
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,2,3,5,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨3,0,5,7,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def terms10 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation11 : Relation := .affine (0,2,5,6)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,3,6,7)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,5,6,7)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,5,8,9)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,6,7,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,3,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (1,5,8,9)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,6,7,8)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (2,5,8,9)
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .affine (5,6,8,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (5,7,8,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨1,0,3,5,8⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨4,0,3,7,8⟩
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨1,2,5,6,8⟩
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def terms27 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause27 : Clause := [(terms27.index facts).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause28 : Clause := [(terms28.index facts).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation29 : Relation := .affine (1,2,5,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,2,6,9)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (0,2,4,6)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (0,4,6,7)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (1,3,6,8)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (1,4,6,7)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def terms38 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause38 : Clause := [(terms38.index facts).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation39 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (0,2,3,6)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (0,6,7,8)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (1,2,4,6)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .affine (1,6,7,9)
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨3,0,2,4,8⟩
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .affine (0,2,6,8)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .affine (1,2,6,8)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .affine (1,4,8,9)
def clause47 : Clause := [(relation47.index facts false).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel)

def relation48 : Relation := .affine (1,5,6,7)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .affine (0,2,6,9)
def clause49 : Clause := [(relation49.index facts false).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel)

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

def steps0 : List Step := [.regular ⟨.polynomial 0,[75,
    4,
    69],⟨areaIndex (0,5,8),true,(38979/125000)⟩⟩,
    .regular ⟨.polynomial 0,[77,
    5,
    70],⟨areaIndex (0,5,9),false,(17153/25000)⟩⟩,
    .regular ⟨.polynomial 1,[50,
    6,
    45],⟨areaIndex (1,5,8),true,(32489/100000)⟩⟩,
    .regular ⟨.polynomial 2,[35,
    7,
    32],⟨areaIndex (2,5,8),true,(290221/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[27,
    8,
    24],⟨areaIndex (3,5,9),false,(397597/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[12,
    7,
    9],⟨areaIndex (5,6,8),true,(2323/8000)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    7,
    10],⟨areaIndex (5,7,8),true,(35873/125000)⟩⟩,
    .regular ⟨.polynomial 6,[105,
    6,
    103,
    95,
    100],⟨areaIndex (0,3,5),true,(77257/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,5),true,(77257/500000)⟩,
    ⟨areaIndex (5,7,8),true,(35873/125000)⟩,
    ⟨areaIndex (5,6,8),true,(2323/8000)⟩,
    ⟨areaIndex (3,5,9),false,(397597/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(290221/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(32489/100000)⟩,
    ⟨areaIndex (0,5,9),false,(17153/25000)⟩,
    ⟨areaIndex (0,5,8),true,(38979/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[106,
    32,
    0,
    48,
    95],⟨areaIndex (2,3,5),true,(131357/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[99,
    8,
    97,
    87,
    81],⟨areaIndex (0,3,5),true,(35437/200000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    31,
    100,
    34,
    97],⟨areaIndex (3,5,7),true,(146781/1000000)⟩⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [5,
    34] ⟨areaIndex (3,5,6),true,(124723/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[107,
    47,
    91,
    106,
    102,
    54,
    1],⟨areaIndex (3,6,7),true,(31939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,5,false⟩,[89,
    17,
    82,
    88,
    115,
    62],⟨areaIndex (1,5,9),false,(77681/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[80,
    49,
    65,
    79,
    59,
    44,
    7],⟨areaIndex (6,7,8),true,(156373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[78,
    46,
    61,
    80,
    117,
    111,
    14],⟨areaIndex (0,5,6),true,(78671/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,6),true,(78671/500000)⟩,
    ⟨areaIndex (6,7,8),true,(156373/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(77681/100000)⟩,
    ⟨areaIndex (3,6,7),true,(31939/250000)⟩,
    ⟨areaIndex (3,5,6),true,(124723/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(146781/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(35437/200000)⟩,
    ⟨areaIndex (2,3,5),true,(131357/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),6,3,5,true⟩,[73,
    38,
    62,
    75,
    76,
    40],⟨areaIndex (3,5,6),false,(13407/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[61,
    2,
    63,
    64,
    116,
    88,
    86],⟨areaIndex (0,6,9),true,(129563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[44,
    29,
    38,
    43,
    8,
    104,
    17],⟨areaIndex (0,5,9),true,(147051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[45,
    30,
    39,
    44,
    80,
    73,
    16],⟨areaIndex (1,5,9),true,(83771/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[46,
    31,
    40,
    45,
    11,
    58,
    16],⟨areaIndex (2,5,9),true,(135021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[47,
    32,
    41,
    46,
    9,
    39,
    15],⟨areaIndex (5,6,9),true,(66933/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[48,
    33,
    42,
    47,
    11,
    39,
    15],⟨areaIndex (5,7,9),true,(27439/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[49,
    34,
    43,
    48,
    10,
    38,
    8],⟨areaIndex (6,7,9),true,(133149/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,9),true,(133149/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(27439/200000)⟩,
    ⟨areaIndex (5,6,9),true,(66933/500000)⟩,
    ⟨areaIndex (2,5,9),true,(135021/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(83771/500000)⟩,
    ⟨areaIndex (0,5,9),true,(147051/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(129563/1000000)⟩,
    ⟨areaIndex (3,5,6),false,(13407/20000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,2,5,false⟩,[32,
    26,
    28,
    2,
    59,
    57],⟨areaIndex (2,5,9),false,(186737/250000)⟩⟩,
    .regular ⟨.polynomial 11,[9,
    119,
    60],⟨areaIndex (0,2,5),true,(171671/500000)⟩⟩,
    .regular ⟨.polynomial 12,[117,
    100,
    13],⟨areaIndex (0,3,7),true,(78439/250000)⟩⟩,
    .regular ⟨.polynomial 13,[11,
    101,
    36],⟨areaIndex (0,5,7),true,(171671/500000)⟩⟩,
    .regular ⟨.polynomial 14,[97,
    9,
    32],⟨areaIndex (0,5,8),true,(333051/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[103,
    11,
    5],⟨areaIndex (0,7,9),true,(5558/15625)⟩⟩,
    .regular ⟨.polynomial 16,[81,
    89,
    18],⟨areaIndex (1,3,5),true,(310723/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[74,
    11,
    35],⟨areaIndex (1,5,8),true,(176771/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,5,8),true,(176771/500000)⟩,
    ⟨areaIndex (1,3,5),true,(310723/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(5558/15625)⟩,
    ⟨areaIndex (0,5,8),true,(333051/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(171671/500000)⟩,
    ⟨areaIndex (0,3,7),true,(78439/250000)⟩,
    ⟨areaIndex (0,2,5),true,(171671/500000)⟩,
    ⟨areaIndex (2,5,9),false,(186737/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 18,[79,
    78,
    17],⟨areaIndex (1,7,8),true,(342373/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[62,
    12,
    37],⟨areaIndex (2,5,8),true,(321021/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[38,
    12,
    36],⟨areaIndex (5,6,8),true,(159933/500000)⟩⟩,
    .regular ⟨.polynomial 21,[39,
    12,
    36],⟨areaIndex (5,7,8),true,(64639/200000)⟩⟩,
    .regular ⟨.polynomial 22,[140,
    4,
    138,
    94,
    96],⟨areaIndex (0,1,8),true,(2107/15625)⟩⟩,
    .regular ⟨.polynomial 23,[129,
    58,
    10,
    64,
    65],⟨areaIndex (0,3,8),true,(182901/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[130,
    59,
    11,
    65,
    125],⟨areaIndex (3,4,7),true,(74667/500000)⟩⟩,
    .regular ⟨.polynomial 24,[124,
    66,
    122,
    0,
    51],⟨areaIndex (0,3,4),true,(188637/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,4),true,(188637/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(74667/500000)⟩,
    ⟨areaIndex (0,3,8),true,(182901/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(2107/15625)⟩,
    ⟨areaIndex (5,7,8),true,(64639/200000)⟩,
    ⟨areaIndex (5,6,8),true,(159933/500000)⟩,
    ⟨areaIndex (2,5,8),true,(321021/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(342373/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 8,[13,
    11,
    2,
    12,
    112],⟨areaIndex (0,3,5),true,(11989/62500)⟩⟩,
    .regular ⟨.polynomial 25,[14,
    5,
    13,
    62,
    113],⟨areaIndex (3,5,7),true,(76443/500000)⟩⟩,
    .regular ⟨.polynomial 26,[109,
    88,
    107,
    10,
    105],⟨areaIndex (1,5,6),true,(48321/500000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [30,
    84] ⟨areaIndex (2,3,6),true,(11967/125000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [9,
    67] ⟨areaIndex (3,5,6),true,(13739/100000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    68] ⟨areaIndex (2,3,5),true,(68943/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[141,
    81,
    30,
    140,
    19,
    88,
    4],⟨areaIndex (3,6,7),true,(16111/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[129,
    58,
    116,
    128,
    20,
    8,
    68],⟨areaIndex (3,7,9),true,(12489/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,7,9),true,(12489/100000)⟩,
    ⟨areaIndex (3,6,7),true,(16111/125000)⟩,
    ⟨areaIndex (2,3,5),true,(68943/500000)⟩,
    ⟨areaIndex (3,5,6),true,(13739/100000)⟩,
    ⟨areaIndex (2,3,6),true,(11967/125000)⟩,
    ⟨areaIndex (1,5,6),true,(48321/500000)⟩,
    ⟨areaIndex (3,5,7),true,(76443/500000)⟩,
    ⟨areaIndex (0,3,5),true,(11989/62500)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[124,
    52,
    117,
    29,
    149,
    5,
    94],⟨areaIndex (1,6,9),true,(23347/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[115,
    84,
    6,
    114,
    16,
    79,
    13],⟨areaIndex (6,7,8),true,(10153/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[113,
    81,
    96,
    115,
    152,
    24,
    21],⟨areaIndex (0,5,6),true,(8209/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[103,
    66,
    98,
    104,
    107,
    76,
    3],⟨areaIndex (3,6,9),true,(128371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[96,
    2,
    98,
    99,
    151,
    22,
    121],⟨areaIndex (0,6,9),true,(65041/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[79,
    64,
    73,
    78,
    157,
    156,
    16],⟨areaIndex (0,1,9),true,(133643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[80,
    65,
    74,
    79,
    13,
    140,
    25],⟨areaIndex (0,5,9),true,(153447/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[81,
    66,
    75,
    80,
    24,
    109,
    23],⟨areaIndex (1,5,9),true,(178311/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,9),true,(178311/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(153447/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(133643/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(65041/500000)⟩,
    ⟨areaIndex (3,6,9),true,(128371/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(8209/50000)⟩,
    ⟨areaIndex (6,7,8),true,(10153/62500)⟩,
    ⟨areaIndex (1,6,9),true,(23347/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[82,
    67,
    76,
    81,
    10,
    94,
    22],⟨areaIndex (2,5,9),true,(1771/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[83,
    68,
    77,
    82,
    13,
    94,
    88],⟨areaIndex (2,6,9),true,(93583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[84,
    69,
    78,
    83,
    13,
    76,
    23],⟨areaIndex (5,6,9),true,(70693/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[85,
    70,
    79,
    84,
    17,
    76,
    23],⟨areaIndex (5,7,9),true,(18093/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[86,
    71,
    80,
    85,
    13,
    75,
    10],⟨areaIndex (6,7,9),true,(134961/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[10,
    155,
    96],⟨areaIndex (0,2,5),true,(17509/50000)⟩⟩,
    .regular ⟨.polynomial 12,[153,
    136,
    15],⟨areaIndex (0,3,7),true,(39361/125000)⟩⟩,
    .regular ⟨.polynomial 13,[12,
    137,
    72],⟨areaIndex (0,5,7),true,(17509/50000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,7),true,(17509/50000)⟩,
    ⟨areaIndex (0,3,7),true,(39361/125000)⟩,
    ⟨areaIndex (0,2,5),true,(17509/50000)⟩,
    ⟨areaIndex (6,7,9),true,(134961/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(18093/125000)⟩,
    ⟨areaIndex (5,6,9),true,(70693/500000)⟩,
    ⟨areaIndex (2,6,9),true,(93583/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(1771/12500)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 14,[133,
    9,
    68],⟨areaIndex (0,5,8),true,(339447/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[139,
    12,
    4],⟨areaIndex (0,7,9),true,(358043/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[23,
    131,
    101],⟨areaIndex (1,2,5),true,(308297/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[132,
    18,
    9],⟨areaIndex (1,2,9),true,(152813/500000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    127,
    23],⟨areaIndex (1,3,5),true,(40879/125000)⟩⟩,
    .regular ⟨.polynomial 31,[128,
    20,
    17],⟨areaIndex (1,3,9),true,(314759/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[113,
    14,
    74],⟨areaIndex (1,5,8),true,(364311/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[118,
    117,
    21],⟨areaIndex (1,7,8),true,(10889/31250)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,7,8),true,(10889/31250)⟩,
    ⟨areaIndex (1,5,8),true,(364311/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(314759/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(40879/125000)⟩,
    ⟨areaIndex (1,2,9),true,(152813/500000)⟩,
    ⟨areaIndex (1,2,5),true,(308297/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(358043/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(339447/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 19,[101,
    15,
    76],⟨areaIndex (2,5,8),true,(1024/3125)⟩⟩,
    .regular ⟨.polynomial 20,[77,
    14,
    75],⟨areaIndex (5,6,8),true,(163693/500000)⟩⟩,
    .regular ⟨.polynomial 21,[78,
    14,
    75],⟨areaIndex (5,7,8),true,(41343/125000)⟩⟩,
    .regular ⟨.polynomial 22,[179,
    4,
    177,
    133,
    135],⟨areaIndex (0,1,8),true,(34489/250000)⟩⟩,
    .regular ⟨.polynomial 23,[36,
    97,
    13,
    103,
    104],⟨areaIndex (0,3,8),true,(36703/200000)⟩⟩,
    .regular ⟨.polynomial 23,[37,
    98,
    14,
    104,
    164],⟨areaIndex (3,4,7),true,(29967/200000)⟩⟩,
    .regular ⟨.polynomial 24,[163,
    105,
    161,
    0,
    90],⟨areaIndex (0,3,4),true,(11801/62500)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    14,
    2,
    15,
    151],⟨areaIndex (0,3,5),true,(196247/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,5),true,(196247/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(11801/62500)⟩,
    ⟨areaIndex (3,4,7),true,(29967/200000)⟩,
    ⟨areaIndex (0,3,8),true,(36703/200000)⟩,
    ⟨areaIndex (0,1,8),true,(34489/250000)⟩,
    ⟨areaIndex (5,7,8),true,(41343/125000)⟩,
    ⟨areaIndex (5,6,8),true,(163693/500000)⟩,
    ⟨areaIndex (2,5,8),true,(1024/3125)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 25,[17,
    5,
    16,
    101,
    152],⟨areaIndex (3,5,7),true,(3919/25000)⟩⟩,
    .regular ⟨.polynomial 26,[14,
    127,
    146,
    10,
    144],⟨areaIndex (1,5,6),true,(19773/200000)⟩⟩,
    .regular ⟨.polynomial 32,[147,
    8,
    128,
    117,
    132],⟨areaIndex (2,6,8),true,(93907/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [36,
    124] ⟨areaIndex (2,3,6),true,(12073/125000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    107] ⟨areaIndex (3,5,6),true,(7031/50000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    108] ⟨areaIndex (2,3,5),true,(70373/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[181,
    121,
    35,
    180,
    23,
    128,
    5],⟨areaIndex (3,6,7),true,(16191/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[169,
    98,
    156,
    168,
    24,
    9,
    108],⟨areaIndex (3,7,9),true,(62539/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9),true,(62539/500000)⟩,
    ⟨areaIndex (3,6,7),true,(16191/125000)⟩,
    ⟨areaIndex (2,3,5),true,(70373/500000)⟩,
    ⟨areaIndex (3,5,6),true,(7031/50000)⟩,
    ⟨areaIndex (2,3,6),true,(12073/125000)⟩,
    ⟨areaIndex (2,6,8),true,(93907/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(19773/200000)⟩,
    ⟨areaIndex (3,5,7),true,(3919/25000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[164,
    92,
    157,
    33,
    189,
    6,
    134],⟨areaIndex (1,6,9),true,(749/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[159,
    28,
    36,
    163,
    194,
    153,
    21],⟨areaIndex (1,2,6),true,(118747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[158,
    127,
    143,
    0,
    148,
    130,
    117],⟨areaIndex (3,6,8),true,(77547/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[157,
    126,
    9,
    1,
    19,
    121,
    16],⟨areaIndex (6,7,8),true,(82243/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[155,
    9,
    138,
    2,
    195,
    189,
    175],⟨areaIndex (0,4,6),true,(77547/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[156,
    10,
    139,
    3,
    195,
    31,
    28],⟨areaIndex (0,5,6),true,(166129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[157,
    11,
    140,
    4,
    27,
    23],⟨areaIndex (1,5,6),true,(98911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[147,
    110,
    142,
    148,
    25,
    120,
    7],⟨areaIndex (3,6,9),true,(128453/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,9),true,(128453/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(98911/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(166129/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(77547/500000)⟩,
    ⟨areaIndex (6,7,8),true,(82243/500000)⟩,
    ⟨areaIndex (3,6,8),true,(77547/500000)⟩,
    ⟨areaIndex (1,2,6),true,(118747/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(749/8000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[140,
    4,
    142,
    143,
    42,
    30,
    165],⟨areaIndex (0,6,9),true,(2613/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[123,
    108,
    117,
    122,
    201,
    200,
    21],⟨areaIndex (0,1,9),true,(134197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[124,
    109,
    118,
    123,
    18,
    184,
    33],⟨areaIndex (0,5,9),true,(155377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[125,
    110,
    119,
    124,
    30,
    153,
    28],⟨areaIndex (1,5,9),true,(91571/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[126,
    111,
    120,
    125,
    14,
    138,
    27],⟨areaIndex (2,5,9),true,(71689/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[127,
    112,
    121,
    126,
    17,
    138,
    18],⟨areaIndex (2,6,9),true,(93801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[128,
    113,
    122,
    127,
    17,
    120,
    28],⟨areaIndex (5,6,9),true,(143303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[129,
    114,
    123,
    128,
    22,
    120,
    28],⟨areaIndex (5,7,9),true,(146781/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,9),true,(146781/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(143303/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(93801/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(71689/500000)⟩,
    ⟨areaIndex (1,5,9),true,(91571/500000)⟩,
    ⟨areaIndex (0,5,9),true,(155377/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(134197/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(2613/20000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[130,
    115,
    124,
    129,
    17,
    119,
    12],⟨areaIndex (6,7,9),true,(8479/62500)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    199,
    142],⟨areaIndex (0,2,4),true,(170547/500000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    200,
    141],⟨areaIndex (0,2,5),true,(352129/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[198,
    181,
    20],⟨areaIndex (0,3,7),true,(39441/125000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    182,
    123],⟨areaIndex (0,4,7),true,(94367/250000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    183,
    118],⟨areaIndex (0,5,7),true,(352129/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[179,
    11,
    114],⟨areaIndex (0,5,8),true,(341377/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[185,
    14,
    6],⟨areaIndex (0,7,9),true,(179657/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,7,9),true,(179657/500000)⟩,
    ⟨areaIndex (0,5,8),true,(341377/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(352129/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(94367/250000)⟩,
    ⟨areaIndex (0,3,7),true,(39441/125000)⟩,
    ⟨areaIndex (0,2,5),true,(352129/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(170547/500000)⟩,
    ⟨areaIndex (6,7,9),true,(8479/62500)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 29,[17,
    22,
    147],⟨areaIndex (1,2,5),true,(155329/500000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    24,
    11],⟨areaIndex (1,2,9),true,(306173/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    173,
    29],⟨areaIndex (1,3,5),true,(332531/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[174,
    161,
    24],⟨areaIndex (1,3,8),true,(170547/500000)⟩⟩,
    .regular ⟨.polynomial 31,[175,
    27,
    20],⟨areaIndex (1,3,9),true,(157539/500000)⟩⟩,
    .regular ⟨.polynomial 17,[160,
    17,
    121],⟨areaIndex (1,5,8),true,(184571/500000)⟩⟩,
    .regular ⟨.polynomial 18,[165,
    164,
    26],⟨areaIndex (1,7,8),true,(175243/500000)⟩⟩,
    .regular ⟨.polynomial 19,[148,
    18,
    123],⟨areaIndex (2,5,8),true,(164689/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,8),true,(164689/500000)⟩,
    ⟨areaIndex (1,7,8),true,(175243/500000)⟩,
    ⟨areaIndex (1,5,8),true,(184571/500000)⟩,
    ⟨areaIndex (1,3,9),true,(157539/500000)⟩,
    ⟨areaIndex (1,3,8),true,(170547/500000)⟩,
    ⟨areaIndex (1,3,5),true,(332531/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(306173/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(155329/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 20,[124,
    17,
    122],⟨areaIndex (5,6,8),true,(329303/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[125,
    17,
    122],⟨areaIndex (5,7,8),true,(332781/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[226,
    4,
    224,
    6,
    182],⟨areaIndex (0,1,8),true,(139353/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[44,
    144,
    15,
    150,
    151],⟨areaIndex (0,3,8),true,(91927/500000)⟩⟩,
    .regular ⟨.polynomial 23,[45,
    145,
    16,
    151,
    211],⟨areaIndex (3,4,7),true,(4691/31250)⟩⟩,
    .regular ⟨.polynomial 24,[16,
    152,
    208,
    0,
    137],⟨areaIndex (0,3,4),true,(47231/250000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    15,
    2,
    16,
    198],⟨areaIndex (0,3,5),true,(197741/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    5,
    17,
    148,
    199],⟨areaIndex (3,5,7),true,(39487/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,7),true,(39487/250000)⟩,
    ⟨areaIndex (0,3,5),true,(197741/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(47231/250000)⟩,
    ⟨areaIndex (3,4,7),true,(4691/31250)⟩,
    ⟨areaIndex (0,3,8),true,(91927/500000)⟩,
    ⟨areaIndex (0,1,8),true,(139353/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(332781/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(329303/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 26,[15,
    174,
    38,
    10,
    191],⟨areaIndex (1,5,6),true,(50001/500000)⟩⟩,
    .regular ⟨.polynomial 32,[39,
    8,
    175,
    164,
    179],⟨areaIndex (2,6,8),true,(94417/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [43,
    171] ⟨areaIndex (2,3,6),true,(12133/125000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    154] ⟨areaIndex (3,5,6),true,(141443/1000000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    155] ⟨areaIndex (2,3,5),true,(5659/40000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[228,
    168,
    39,
    227,
    25,
    175,
    5],⟨areaIndex (3,6,7),true,(64881/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[229,
    169,
    40,
    228,
    25,
    170,
    151],⟨areaIndex (4,6,7),true,(64689/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[217,
    146,
    204,
    216,
    27,
    10,
    156],⟨areaIndex (3,7,9),true,(1956/15625)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,7,9),true,(1956/15625)⟩,
    ⟨areaIndex (4,6,7),true,(64689/500000)⟩,
    ⟨areaIndex (3,6,7),true,(64881/500000)⟩,
    ⟨areaIndex (2,3,5),true,(5659/40000)⟩,
    ⟨areaIndex (3,5,6),true,(141443/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(12133/125000)⟩,
    ⟨areaIndex (2,6,8),true,(94417/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(50001/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[212,
    140,
    205,
    37,
    237,
    7,
    182],⟨areaIndex (1,6,9),true,(46873/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[207,
    32,
    40,
    211,
    242,
    201,
    23],⟨areaIndex (1,2,6),true,(118813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[206,
    175,
    191,
    0,
    22,
    178,
    165],⟨areaIndex (3,6,8),true,(77557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[205,
    174,
    10,
    1,
    20,
    169,
    17],⟨areaIndex (6,7,8),true,(165101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[203,
    10,
    186,
    2,
    243,
    34,
    223],⟨areaIndex (0,4,6),true,(77557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[204,
    11,
    187,
    3,
    243,
    34,
    30],⟨areaIndex (0,5,6),true,(41679/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[205,
    12,
    188,
    4,
    29,
    24],⟨areaIndex (1,5,6),true,(20007/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[195,
    8,
    190,
    196,
    26,
    168,
    7],⟨areaIndex (3,6,9),true,(128511/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,9),true,(128511/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(20007/200000)⟩,
    ⟨areaIndex (0,5,6),true,(41679/250000)⟩,
    ⟨areaIndex (0,4,6),true,(77557/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165101/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(77557/500000)⟩,
    ⟨areaIndex (1,2,6),true,(118813/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(46873/500000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[188,
    4,
    190,
    191,
    46,
    32,
    213],⟨areaIndex (0,6,9),true,(32733/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[171,
    156,
    165,
    170,
    249,
    248,
    22],⟨areaIndex (0,1,9),true,(67223/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[172,
    157,
    166,
    171,
    19,
    232,
    35],⟨areaIndex (0,5,9),true,(38997/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[173,
    158,
    167,
    172,
    32,
    201,
    29],⟨areaIndex (1,5,9),true,(23123/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[174,
    159,
    168,
    173,
    15,
    186,
    28],⟨areaIndex (2,5,9),true,(143811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[175,
    160,
    169,
    174,
    18,
    186,
    19],⟨areaIndex (2,6,9),true,(93977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[176,
    161,
    170,
    175,
    18,
    168,
    29],⟨areaIndex (5,6,9),true,(8987/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[177,
    162,
    171,
    176,
    23,
    168,
    29],⟨areaIndex (5,7,9),true,(36839/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,7,9),true,(36839/250000)⟩,
    ⟨areaIndex (5,6,9),true,(8987/62500)⟩,
    ⟨areaIndex (2,6,9),true,(93977/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(143811/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(23123/125000)⟩,
    ⟨areaIndex (0,5,9),true,(38997/250000)⟩,
    ⟨areaIndex (0,1,9),true,(67223/500000)⟩,
    ⟨areaIndex (0,6,9),true,(32733/250000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[178,
    163,
    172,
    177,
    18,
    17,
    12],⟨areaIndex (6,7,9),true,(67909/500000)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    247,
    190],⟨areaIndex (0,2,4),true,(170557/500000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    248,
    189],⟨areaIndex (0,2,5),true,(88179/250000)⟩⟩,
    .regular ⟨.polynomial 12,[246,
    229,
    21],⟨areaIndex (0,3,7),true,(157881/500000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    230,
    21],⟨areaIndex (0,4,7),true,(94373/250000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    231,
    166],⟨areaIndex (0,5,7),true,(88179/250000)⟩⟩,
    .regular ⟨.polynomial 14,[227,
    11,
    162],⟨areaIndex (0,5,8),true,(85497/250000)⟩⟩,
    .regular ⟨.polynomial 15,[233,
    14,
    6],⟨areaIndex (0,7,9),true,(1439/4000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,9),true,(1439/4000)⟩,
    ⟨areaIndex (0,5,8),true,(85497/250000)⟩,
    ⟨areaIndex (0,5,7),true,(88179/250000)⟩,
    ⟨areaIndex (0,4,7),true,(94373/250000)⟩,
    ⟨areaIndex (0,3,7),true,(157881/500000)⟩,
    ⟨areaIndex (0,2,5),true,(88179/250000)⟩,
    ⟨areaIndex (0,2,4),true,(170557/500000)⟩,
    ⟨areaIndex (6,7,9),true,(67909/500000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 29,[17,
    22,
    195],⟨areaIndex (1,2,5),true,(38981/125000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    24,
    11],⟨areaIndex (1,2,9),true,(38317/125000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    221,
    30],⟨areaIndex (1,3,5),true,(167239/500000)⟩⟩,
    .regular ⟨.polynomial 35,[222,
    209,
    24],⟨areaIndex (1,3,8),true,(170557/500000)⟩⟩,
    .regular ⟨.polynomial 31,[223,
    27,
    20],⟨areaIndex (1,3,9),true,(315257/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[208,
    17,
    169],⟨areaIndex (1,5,8),true,(46373/125000)⟩⟩,
    .regular ⟨.polynomial 18,[213,
    212,
    26],⟨areaIndex (1,7,8),true,(351101/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[196,
    18,
    171],⟨areaIndex (2,5,8),true,(329811/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,8),true,(329811/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(351101/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(46373/125000)⟩,
    ⟨areaIndex (1,3,9),true,(315257/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(170557/500000)⟩,
    ⟨areaIndex (1,3,5),true,(167239/500000)⟩,
    ⟨areaIndex (1,2,9),true,(38317/125000)⟩,
    ⟨areaIndex (1,2,5),true,(38981/125000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 20,[172,
    17,
    170],⟨areaIndex (5,6,8),true,(5153/15625)⟩⟩,
    .regular ⟨.polynomial 21,[173,
    17,
    170],⟨areaIndex (5,7,8),true,(83339/250000)⟩⟩,
    .regular ⟨.polynomial 22,[274,
    4,
    272,
    6,
    230],⟨areaIndex (0,1,8),true,(69943/500000)⟩⟩,
    .regular ⟨.polynomial 23,[45,
    192,
    15,
    198,
    199],⟨areaIndex (0,3,8),true,(91993/500000)⟩⟩,
    .regular ⟨.polynomial 23,[46,
    193,
    16,
    199,
    259],⟨areaIndex (3,4,7),true,(150219/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[16,
    200,
    256,
    0,
    185],⟨areaIndex (0,3,4),true,(188971/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    15,
    2,
    16,
    246],⟨areaIndex (0,3,5),true,(198231/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    5,
    17,
    196,
    247],⟨areaIndex (3,5,7),true,(39577/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,7),true,(39577/250000)⟩,
    ⟨areaIndex (0,3,5),true,(198231/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(188971/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(150219/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(91993/500000)⟩,
    ⟨areaIndex (0,1,8),true,(69943/500000)⟩,
    ⟨areaIndex (5,7,8),true,(83339/250000)⟩,
    ⟨areaIndex (5,6,8),true,(5153/15625)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 26,[15,
    222,
    38,
    10,
    239],⟨areaIndex (1,5,6),true,(100489/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[39,
    8,
    223,
    212,
    227],⟨areaIndex (2,6,8),true,(3783/40000)⟩⟩,
    .regular ⟨.polynomial 36,[13,
    194,
    30,
    203,
    173],⟨areaIndex (1,4,9),true,(7313/62500)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [45,
    220] ⟨areaIndex (2,3,6),true,(97239/1000000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    203] ⟨areaIndex (3,5,6),true,(141653/1000000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [13,
    204] ⟨areaIndex (2,3,5),true,(141661/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[277,
    217,
    40,
    276,
    26,
    224,
    6],⟨areaIndex (3,6,7),true,(64919/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[278,
    218,
    41,
    277,
    26,
    219,
    200],⟨areaIndex (4,6,7),true,(129381/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,6,7),true,(129381/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(64919/500000)⟩,
    ⟨areaIndex (2,3,5),true,(141661/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(141653/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(97239/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(7313/62500)⟩,
    ⟨areaIndex (2,6,8),true,(3783/40000)⟩,
    ⟨areaIndex (1,5,6),true,(100489/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[266,
    195,
    253,
    265,
    28,
    11,
    205],⟨areaIndex (3,7,9),true,(125223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[261,
    189,
    254,
    38,
    286,
    8,
    231],⟨areaIndex (1,6,9),true,(46899/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[256,
    33,
    41,
    260,
    291,
    250,
    24],⟨areaIndex (1,2,6),true,(118857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[255,
    224,
    240,
    0,
    23,
    227,
    214],⟨areaIndex (3,6,8),true,(19391/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[254,
    223,
    11,
    1,
    21,
    218,
    18],⟨areaIndex (6,7,8),true,(165289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[252,
    11,
    235,
    2,
    292,
    35,
    272],⟨areaIndex (0,4,6),true,(19391/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[253,
    12,
    236,
    3,
    292,
    35,
    31],⟨areaIndex (0,5,6),true,(83453/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[254,
    13,
    237,
    4,
    30,
    25],⟨areaIndex (1,5,6),true,(100511/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,5,6),true,(100511/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(83453/500000)⟩,
    ⟨areaIndex (0,4,6),true,(19391/125000)⟩,
    ⟨areaIndex (6,7,8),true,(165289/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(19391/125000)⟩,
    ⟨areaIndex (1,2,6),true,(118857/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(46899/500000)⟩,
    ⟨areaIndex (3,7,9),true,(125223/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[252,
    11,
    0,
    251,
    13,
    217,
    208],⟨areaIndex (4,6,9),true,(96517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[245,
    9,
    240,
    246,
    28,
    218,
    8],⟨areaIndex (3,6,9),true,(64271/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[238,
    5,
    240,
    241,
    48,
    34,
    263],⟨areaIndex (0,6,9),true,(819/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[221,
    206,
    215,
    220,
    299,
    298,
    24],⟨areaIndex (0,1,9),true,(134541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[222,
    207,
    216,
    221,
    21,
    282,
    37],⟨areaIndex (0,5,9),true,(19523/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[223,
    208,
    217,
    222,
    34,
    251,
    31],⟨areaIndex (1,5,9),true,(9283/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[224,
    209,
    218,
    223,
    16,
    236,
    30],⟨areaIndex (2,5,9),true,(143921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[225,
    210,
    219,
    224,
    19,
    236,
    21],⟨areaIndex (2,6,9),true,(94037/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,6,9),true,(94037/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(143921/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(9283/50000)⟩,
    ⟨areaIndex (0,5,9),true,(19523/125000)⟩,
    ⟨areaIndex (0,1,9),true,(134541/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(819/6250)⟩,
    ⟨areaIndex (3,6,9),true,(64271/500000)⟩,
    ⟨areaIndex (4,6,9),true,(96517/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[226,
    211,
    220,
    225,
    19,
    218,
    31],⟨areaIndex (5,6,9),true,(143917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[227,
    212,
    221,
    226,
    25,
    218,
    31],⟨areaIndex (5,7,9),true,(147523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[228,
    213,
    222,
    227,
    19,
    18,
    13],⟨areaIndex (6,7,9),true,(135867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,4,7,true⟩,[217,
    205,
    214,
    10,
    19,
    215],⟨areaIndex (4,7,9),false,(17301/31250)⟩⟩,
    .regular ⟨.polynomial 33,[14,
    298,
    241],⟨areaIndex (0,2,4),true,(42641/125000)⟩⟩,
    .regular ⟨.polynomial 11,[14,
    299,
    240],⟨areaIndex (0,2,5),true,(176453/500000)⟩⟩,
    .regular ⟨.polynomial 12,[297,
    280,
    23],⟨areaIndex (0,3,7),true,(157919/500000)⟩⟩,
    .regular ⟨.polynomial 34,[17,
    281,
    23],⟨areaIndex (0,4,7),true,(377509/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,7),true,(377509/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(157919/500000)⟩,
    ⟨areaIndex (0,2,5),true,(176453/500000)⟩,
    ⟨areaIndex (0,2,4),true,(42641/125000)⟩,
    ⟨areaIndex (4,7,9),false,(17301/31250)⟩,
    ⟨areaIndex (6,7,9),true,(135867/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(147523/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(143917/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 13,[17,
    282,
    217],⟨areaIndex (0,5,7),true,(176453/500000)⟩⟩,
    .regular ⟨.polynomial 14,[278,
    12,
    213],⟨areaIndex (0,5,8),true,(42773/125000)⟩⟩,
    .regular ⟨.polynomial 15,[284,
    15,
    7],⟨areaIndex (0,7,9),true,(359907/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[19,
    24,
    246],⟨areaIndex (1,2,5),true,(19523/62500)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    26,
    12],⟨areaIndex (1,2,9),true,(76673/250000)⟩⟩,
    .regular ⟨.polynomial 16,[21,
    272,
    32],⟨areaIndex (1,3,5),true,(83791/250000)⟩⟩,
    .regular ⟨.polynomial 35,[273,
    260,
    26],⟨areaIndex (1,3,8),true,(42641/125000)⟩⟩,
    .regular ⟨.polynomial 31,[274,
    29,
    21],⟨areaIndex (1,3,9),true,(15767/50000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,3,9),true,(15767/50000)⟩,
    ⟨areaIndex (1,3,8),true,(42641/125000)⟩,
    ⟨areaIndex (1,3,5),true,(83791/250000)⟩,
    ⟨areaIndex (1,2,9),true,(76673/250000)⟩,
    ⟨areaIndex (1,2,5),true,(19523/62500)⟩,
    ⟨areaIndex (0,7,9),true,(359907/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(42773/125000)⟩,
    ⟨areaIndex (0,5,7),true,(176453/500000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 17,[259,
    18,
    220],⟨areaIndex (1,5,8),true,(18583/50000)⟩⟩,
    .regular ⟨.polynomial 18,[264,
    263,
    28],⟨areaIndex (1,7,8),true,(351289/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[247,
    19,
    222],⟨areaIndex (2,5,8),true,(329921/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[223,
    18,
    221],⟨areaIndex (5,6,8),true,(329917/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[224,
    18,
    221],⟨areaIndex (5,7,8),true,(333523/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[325,
    4,
    323,
    6,
    281],⟨areaIndex (0,1,8),true,(140083/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[48,
    243,
    15,
    249,
    250],⟨areaIndex (0,3,8),true,(18403/100000)⟩⟩,
    .regular ⟨.polynomial 23,[49,
    244,
    16,
    250,
    310],⟨areaIndex (3,4,7),true,(9391/62500)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,7),true,(9391/62500)⟩,
    ⟨areaIndex (0,3,8),true,(18403/100000)⟩,
    ⟨areaIndex (0,1,8),true,(140083/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(333523/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(329917/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329921/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(351289/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(18583/50000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 24,[16,
    251,
    307,
    0,
    236],⟨areaIndex (0,3,4),true,(18899/100000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    15,
    2,
    16,
    297],⟨areaIndex (0,3,5),true,(19839/100000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    5,
    17,
    247,
    298],⟨areaIndex (3,5,7),true,(158417/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[15,
    273,
    40,
    10,
    290],⟨areaIndex (1,5,6),true,(6293/62500)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    8,
    274,
    263,
    278],⟨areaIndex (2,6,8),true,(94633/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [46,
    270] ⟨areaIndex (2,3,6),true,(6081/62500)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    253] ⟨areaIndex (3,5,6),true,(141707/1000000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    254] ⟨areaIndex (2,3,5),true,(35427/250000)⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,5),true,(35427/250000)⟩,
    ⟨areaIndex (3,5,6),true,(141707/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(6081/62500)⟩,
    ⟨areaIndex (2,6,8),true,(94633/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(6293/62500)⟩,
    ⟨areaIndex (3,5,7),true,(158417/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(19839/100000)⟩,
    ⟨areaIndex (0,3,4),true,(18899/100000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[327,
    267,
    41,
    326,
    25,
    274,
    5],⟨areaIndex (3,6,7),true,(64931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[328,
    268,
    42,
    327,
    25,
    269,
    250],⟨areaIndex (4,6,7),true,(129383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[316,
    245,
    303,
    315,
    27,
    10,
    255],⟨areaIndex (3,7,9),true,(31309/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[311,
    239,
    304,
    38,
    336,
    7,
    281],⟨areaIndex (1,6,9),true,(93819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[306,
    33,
    41,
    310,
    341,
    300,
    23],⟨areaIndex (1,2,6),true,(29719/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[305,
    274,
    290,
    0,
    22,
    277,
    264],⟨areaIndex (3,6,8),true,(77567/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[304,
    273,
    10,
    1,
    20,
    268,
    17],⟨areaIndex (6,7,8),true,(82673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[302,
    10,
    285,
    2,
    342,
    34,
    322],⟨areaIndex (0,4,6),true,(77567/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,6),true,(77567/500000)⟩,
    ⟨areaIndex (6,7,8),true,(82673/500000)⟩,
    ⟨areaIndex (3,6,8),true,(77567/500000)⟩,
    ⟨areaIndex (1,2,6),true,(29719/250000)⟩,
    ⟨areaIndex (1,6,9),true,(93819/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(31309/250000)⟩,
    ⟨areaIndex (4,6,7),true,(129383/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(64931/500000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[303,
    11,
    286,
    3,
    342,
    34,
    30],⟨areaIndex (0,5,6),true,(166969/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[304,
    12,
    287,
    4,
    29,
    24],⟨areaIndex (1,5,6),true,(50349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[294,
    8,
    289,
    295,
    26,
    267,
    7],⟨areaIndex (3,6,9),true,(32139/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[287,
    4,
    289,
    290,
    47,
    32,
    312],⟨areaIndex (0,6,9),true,(131079/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[270,
    255,
    264,
    269,
    348,
    347,
    22],⟨areaIndex (0,1,9),true,(8411/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[271,
    256,
    265,
    270,
    19,
    331,
    35],⟨areaIndex (0,5,9),true,(19531/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[272,
    257,
    266,
    271,
    32,
    300,
    29],⟨areaIndex (1,5,9),true,(185903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[273,
    258,
    267,
    272,
    15,
    285,
    28],⟨areaIndex (2,5,9),true,(143949/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,9),true,(143949/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(185903/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(19531/125000)⟩,
    ⟨areaIndex (0,1,9),true,(8411/62500)⟩,
    ⟨areaIndex (0,6,9),true,(131079/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(32139/250000)⟩,
    ⟨areaIndex (1,5,6),true,(50349/500000)⟩,
    ⟨areaIndex (0,5,6),true,(166969/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[274,
    259,
    268,
    273,
    18,
    285,
    19],⟨areaIndex (2,6,9),true,(94057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[275,
    260,
    269,
    274,
    18,
    267,
    29],⟨areaIndex (5,6,9),true,(143949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[276,
    261,
    270,
    275,
    23,
    267,
    29],⟨areaIndex (5,7,9),true,(36893/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[277,
    262,
    271,
    276,
    18,
    17,
    12],⟨areaIndex (6,7,9),true,(135883/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    346,
    289],⟨areaIndex (0,2,4),true,(170567/500000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    347,
    288],⟨areaIndex (0,2,5),true,(352969/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[345,
    328,
    21],⟨areaIndex (0,3,7),true,(157931/500000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    329,
    21],⟨areaIndex (0,4,7),true,(377517/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,4,7),true,(377517/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(157931/500000)⟩,
    ⟨areaIndex (0,2,5),true,(352969/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(170567/500000)⟩,
    ⟨areaIndex (6,7,9),true,(135883/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(36893/250000)⟩,
    ⟨areaIndex (5,6,9),true,(143949/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(94057/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 13,[15,
    330,
    265],⟨areaIndex (0,5,7),true,(352969/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[326,
    11,
    261],⟨areaIndex (0,5,8),true,(42781/125000)⟩⟩,
    .regular ⟨.polynomial 15,[332,
    14,
    6],⟨areaIndex (0,7,9),true,(179981/500000)⟩⟩,
    .regular ⟨.polynomial 29,[17,
    22,
    294],⟨areaIndex (1,2,5),true,(156287/500000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    24,
    11],⟨areaIndex (1,2,9),true,(4793/15625)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    320,
    30],⟨areaIndex (1,3,5),true,(67081/200000)⟩⟩,
    .regular ⟨.polynomial 35,[321,
    308,
    24],⟨areaIndex (1,3,8),true,(170567/500000)⟩⟩,
    .regular ⟨.polynomial 31,[322,
    27,
    20],⟨areaIndex (1,3,9),true,(2523/8000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,3,9),true,(2523/8000)⟩,
    ⟨areaIndex (1,3,8),true,(170567/500000)⟩,
    ⟨areaIndex (1,3,5),true,(67081/200000)⟩,
    ⟨areaIndex (1,2,9),true,(4793/15625)⟩,
    ⟨areaIndex (1,2,5),true,(156287/500000)⟩,
    ⟨areaIndex (0,7,9),true,(179981/500000)⟩,
    ⟨areaIndex (0,5,8),true,(42781/125000)⟩,
    ⟨areaIndex (0,5,7),true,(352969/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 17,[307,
    17,
    268],⟨areaIndex (1,5,8),true,(371903/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[312,
    311,
    26],⟨areaIndex (1,7,8),true,(175673/500000)⟩⟩,
    .regular ⟨.polynomial 19,[295,
    18,
    270],⟨areaIndex (2,5,8),true,(329949/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[271,
    17,
    269],⟨areaIndex (5,6,8),true,(329949/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[272,
    17,
    269],⟨areaIndex (5,7,8),true,(83393/250000)⟩⟩,
    .regular ⟨.polynomial 22,[373,
    4,
    371,
    6,
    329],⟨areaIndex (0,1,8),true,(140153/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[45,
    291,
    15,
    297,
    298],⟨areaIndex (0,3,8),true,(36809/200000)⟩⟩,
    .regular ⟨.polynomial 23,[46,
    292,
    16,
    298,
    358],⟨areaIndex (3,4,7),true,(37567/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,7),true,(37567/250000)⟩,
    ⟨areaIndex (0,3,8),true,(36809/200000)⟩,
    ⟨areaIndex (0,1,8),true,(140153/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(83393/250000)⟩,
    ⟨areaIndex (5,6,8),true,(329949/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329949/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(175673/500000)⟩,
    ⟨areaIndex (1,5,8),true,(371903/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 24,[16,
    299,
    355,
    0,
    284],⟨areaIndex (0,3,4),true,(188997/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    15,
    2,
    16,
    345],⟨areaIndex (0,3,5),true,(99221/500000)⟩⟩,
    .regular ⟨.polynomial 25,[19,
    5,
    17,
    295,
    346],⟨areaIndex (3,5,7),true,(158451/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[15,
    321,
    38,
    10,
    338],⟨areaIndex (1,5,6),true,(25191/250000)⟩⟩,
    .regular ⟨.polynomial 32,[39,
    8,
    322,
    311,
    326],⟨areaIndex (2,6,8),true,(94653/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [44,
    318] ⟨areaIndex (2,3,6),true,(48657/500000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    301] ⟨areaIndex (3,5,6),true,(3543/25000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    302] ⟨areaIndex (2,3,5),true,(3543/25000)⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,5),true,(3543/25000)⟩,
    ⟨areaIndex (3,5,6),true,(3543/25000)⟩,
    ⟨areaIndex (2,3,6),true,(48657/500000)⟩,
    ⟨areaIndex (2,6,8),true,(94653/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(25191/250000)⟩,
    ⟨areaIndex (3,5,7),true,(158451/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(99221/500000)⟩,
    ⟨areaIndex (0,3,4),true,(188997/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[375,
    315,
    39,
    374,
    25,
    322,
    5],⟨areaIndex (3,6,7),true,(129869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[376,
    316,
    40,
    375,
    25,
    317,
    298],⟨areaIndex (4,6,7),true,(16173/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[364,
    293,
    351,
    363,
    27,
    10,
    303],⟨areaIndex (3,7,9),true,(3131/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[359,
    287,
    352,
    37,
    384,
    7,
    329],⟨areaIndex (1,6,9),true,(93827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[354,
    32,
    40,
    358,
    389,
    348,
    23],⟨areaIndex (1,2,6),true,(118883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[353,
    322,
    338,
    0,
    22,
    325,
    312],⟨areaIndex (3,6,8),true,(155137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[352,
    321,
    10,
    1,
    20,
    316,
    17],⟨areaIndex (6,7,8),true,(41341/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[350,
    10,
    333,
    2,
    390,
    34,
    370],⟨areaIndex (0,4,6),true,(155137/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,6),true,(155137/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(41341/250000)⟩,
    ⟨areaIndex (3,6,8),true,(155137/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(118883/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93827/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(3131/25000)⟩,
    ⟨areaIndex (4,6,7),true,(16173/125000)⟩,
    ⟨areaIndex (3,6,7),true,(129869/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[351,
    11,
    334,
    3,
    390,
    34,
    30],⟨areaIndex (0,5,6),true,(16699/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[352,
    12,
    335,
    4,
    29,
    24],⟨areaIndex (1,5,6),true,(100767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[342,
    8,
    337,
    343,
    26,
    315,
    7],⟨areaIndex (3,6,9),true,(64281/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[335,
    4,
    337,
    338,
    46,
    32,
    360],⟨areaIndex (0,6,9),true,(131093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[318,
    303,
    312,
    317,
    396,
    395,
    22],⟨areaIndex (0,1,9),true,(134589/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[319,
    304,
    313,
    318,
    19,
    379,
    35],⟨areaIndex (0,5,9),true,(39067/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[320,
    305,
    314,
    319,
    32,
    348,
    29],⟨areaIndex (1,5,9),true,(185989/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[321,
    306,
    315,
    320,
    15,
    333,
    28],⟨areaIndex (2,5,9),true,(143957/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,5,9),true,(143957/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(185989/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(39067/250000)⟩,
    ⟨areaIndex (0,1,9),true,(134589/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(131093/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(64281/500000)⟩,
    ⟨areaIndex (1,5,6),true,(100767/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(16699/100000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[322,
    307,
    316,
    321,
    18,
    333,
    19],⟨areaIndex (2,6,9),true,(5879/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[323,
    308,
    317,
    322,
    18,
    315,
    29],⟨areaIndex (5,6,9),true,(143957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[324,
    309,
    318,
    323,
    23,
    315,
    29],⟨areaIndex (5,7,9),true,(147587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[325,
    310,
    319,
    324,
    18,
    17,
    12],⟨areaIndex (6,7,9),true,(8493/62500)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    394,
    337],⟨areaIndex (0,2,4),true,(341137/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    395,
    336],⟨areaIndex (0,2,5),true,(35299/100000)⟩⟩,
    .regular ⟨.polynomial 12,[393,
    376,
    21],⟨areaIndex (0,3,7),true,(315869/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    377,
    21],⟨areaIndex (0,4,7),true,(377521/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,7),true,(377521/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(315869/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(35299/100000)⟩,
    ⟨areaIndex (0,2,4),true,(341137/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(8493/62500)⟩,
    ⟨areaIndex (5,7,9),true,(147587/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(143957/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(5879/62500)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 13,[15,
    378,
    313],⟨areaIndex (0,5,7),true,(35299/100000)⟩⟩,
    .regular ⟨.polynomial 14,[374,
    11,
    309],⟨areaIndex (0,5,8),true,(85567/250000)⟩⟩,
    .regular ⟨.polynomial 15,[380,
    14,
    6],⟨areaIndex (0,7,9),true,(359981/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[17,
    22,
    342],⟨areaIndex (1,2,5),true,(6253/20000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    24,
    11],⟨areaIndex (1,2,9),true,(153387/500000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    368,
    30],⟨areaIndex (1,3,5),true,(335487/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[369,
    356,
    24],⟨areaIndex (1,3,8),true,(341137/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[370,
    27,
    20],⟨areaIndex (1,3,9),true,(315389/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,3,9),true,(315389/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(341137/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(335487/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(153387/500000)⟩,
    ⟨areaIndex (1,2,5),true,(6253/20000)⟩,
    ⟨areaIndex (0,7,9),true,(359981/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(85567/250000)⟩,
    ⟨areaIndex (0,5,7),true,(35299/100000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 37,[365,
    359,
    30],⟨areaIndex (1,4,7),true,(39423/125000)⟩⟩,
    .regular ⟨.polynomial 17,[356,
    18,
    317],⟨areaIndex (1,5,8),true,(371989/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[361,
    360,
    27],⟨areaIndex (1,7,8),true,(87841/250000)⟩⟩,
    .regular ⟨.polynomial 19,[344,
    19,
    319],⟨areaIndex (2,5,8),true,(329957/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[320,
    18,
    318],⟨areaIndex (5,6,8),true,(329957/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[321,
    18,
    318],⟨areaIndex (5,7,8),true,(333587/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[422,
    4,
    420,
    7,
    378],⟨areaIndex (0,1,8),true,(140179/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[46,
    340,
    16,
    346,
    347],⟨areaIndex (0,3,8),true,(184049/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,8),true,(184049/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(140179/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(333587/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(329957/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329957/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(87841/250000)⟩,
    ⟨areaIndex (1,5,8),true,(371989/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(39423/125000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 23,[47,
    341,
    17,
    347,
    407],⟨areaIndex (3,4,7),true,(150271/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[17,
    348,
    404,
    0,
    333],⟨areaIndex (0,3,4),true,(189/1000)⟩⟩,
    .regular ⟨.polynomial 8,[19,
    16,
    2,
    17,
    394],⟨areaIndex (0,3,5),true,(99229/500000)⟩⟩,
    .regular ⟨.polynomial 25,[20,
    5,
    18,
    344,
    395],⟨areaIndex (3,5,7),true,(158461/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[16,
    370,
    39,
    10,
    387],⟨areaIndex (1,5,6),true,(100791/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[40,
    8,
    371,
    360,
    375],⟨areaIndex (2,6,8),true,(94659/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [45,
    367] ⟨areaIndex (2,3,6),true,(97319/1000000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    350] ⟨areaIndex (3,5,6),true,(35431/250000)⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,6),true,(35431/250000)⟩,
    ⟨areaIndex (2,3,6),true,(97319/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(94659/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(100791/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(158461/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(99229/500000)⟩,
    ⟨areaIndex (0,3,4),true,(189/1000)⟩,
    ⟨areaIndex (3,4,7),true,(150271/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    351] ⟨areaIndex (2,3,5),true,(35431/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[424,
    364,
    40,
    423,
    26,
    371,
    5],⟨areaIndex (3,6,7),true,(129871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,4,7,false⟩,[419,
    0,
    404,
    421,
    414,
    9],⟨areaIndex (4,6,7),false,(278697/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,5,7,false⟩,[420,
    1,
    405,
    422,
    408,
    7],⟨areaIndex (5,6,7),false,(556033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[414,
    343,
    401,
    413,
    29,
    11,
    353],⟨areaIndex (3,7,9),true,(125241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,6,7,true⟩,[415,
    344,
    402,
    414,
    407,
    2,
    336],⟨areaIndex (6,7,9),false,(489863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[410,
    338,
    403,
    40,
    435,
    9,
    380],⟨areaIndex (1,6,9),true,(9383/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[405,
    35,
    43,
    409,
    440,
    399,
    26],⟨areaIndex (1,2,6),true,(59443/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,2,6),true,(59443/500000)⟩,
    ⟨areaIndex (1,6,9),true,(9383/100000)⟩,
    ⟨areaIndex (6,7,9),false,(489863/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(125241/1000000)⟩,
    ⟨areaIndex (5,6,7),false,(556033/1000000)⟩,
    ⟨areaIndex (4,6,7),false,(278697/500000)⟩,
    ⟨areaIndex (3,6,7),true,(129871/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(35431/250000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[404,
    373,
    389,
    0,
    25,
    376,
    363],⟨areaIndex (3,6,8),true,(77569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[403,
    372,
    12,
    1,
    22,
    367,
    19],⟨areaIndex (6,7,8),true,(165369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[401,
    12,
    384,
    2,
    441,
    37,
    421],⟨areaIndex (0,4,6),true,(77569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[402,
    13,
    385,
    3,
    441,
    37,
    33],⟨areaIndex (0,5,6),true,(166997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[403,
    14,
    386,
    4,
    32,
    26],⟨areaIndex (1,5,6),true,(100793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[393,
    59,
    388,
    394,
    29,
    366,
    8],⟨areaIndex (3,6,9),true,(32141/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[386,
    4,
    388,
    389,
    49,
    35,
    411],⟨areaIndex (0,6,9),true,(65549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[369,
    354,
    363,
    368,
    447,
    446,
    24],⟨areaIndex (0,1,9),true,(67297/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,1,9),true,(67297/500000)⟩,
    ⟨areaIndex (0,6,9),true,(65549/500000)⟩,
    ⟨areaIndex (3,6,9),true,(32141/250000)⟩,
    ⟨areaIndex (1,5,6),true,(100793/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(166997/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(77569/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165369/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(77569/500000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[370,
    355,
    364,
    369,
    21,
    430,
    38],⟨areaIndex (0,5,9),true,(6251/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[371,
    356,
    365,
    370,
    35,
    399,
    31],⟨areaIndex (1,5,9),true,(186019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[372,
    357,
    366,
    371,
    17,
    384,
    30],⟨areaIndex (2,5,9),true,(143959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[373,
    358,
    367,
    372,
    20,
    384,
    21],⟨areaIndex (2,6,9),true,(47033/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[374,
    359,
    368,
    373,
    20,
    366,
    31],⟨areaIndex (5,6,9),true,(143959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[375,
    360,
    369,
    374,
    25,
    366,
    31],⟨areaIndex (5,7,9),true,(18449/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[376,
    361,
    370,
    375,
    20,
    68,
    12],⟨areaIndex (6,7,9),true,(135889/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    445,
    388],⟨areaIndex (0,2,4),true,(170569/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,4),true,(170569/500000)⟩,
    ⟨areaIndex (6,7,9),true,(135889/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(18449/125000)⟩,
    ⟨areaIndex (5,6,9),true,(143959/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(47033/500000)⟩,
    ⟨areaIndex (2,5,9),true,(143959/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(186019/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(6251/40000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 11,[12,
    446,
    387],⟨areaIndex (0,2,5),true,(352997/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[444,
    427,
    23],⟨areaIndex (0,3,7),true,(315871/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    428,
    72],⟨areaIndex (0,4,7),true,(188761/500000)⟩⟩,
    .regular ⟨.polynomial 13,[15,
    429,
    364],⟨areaIndex (0,5,7),true,(352997/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[425,
    11,
    360],⟨areaIndex (0,5,8),true,(13691/40000)⟩⟩,
    .regular ⟨.polynomial 15,[431,
    14,
    6],⟨areaIndex (0,7,9),true,(359987/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[17,
    22,
    393],⟨areaIndex (1,2,5),true,(312679/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    24,
    11],⟨areaIndex (1,2,9),true,(153391/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (1,2,9),true,(153391/500000)⟩,
    ⟨areaIndex (1,2,5),true,(312679/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(359987/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(13691/40000)⟩,
    ⟨areaIndex (0,5,7),true,(352997/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(188761/500000)⟩,
    ⟨areaIndex (0,3,7),true,(315871/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(352997/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 16,[19,
    419,
    32],⟨areaIndex (1,3,5),true,(335517/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[420,
    407,
    24],⟨areaIndex (1,3,8),true,(170569/500000)⟩⟩,
    .regular ⟨.polynomial 31,[421,
    27,
    20],⟨areaIndex (1,3,9),true,(157697/500000)⟩⟩,
    .regular ⟨.polynomial 17,[406,
    17,
    367],⟨areaIndex (1,5,8),true,(372019/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[411,
    410,
    26],⟨areaIndex (1,7,8),true,(351369/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[394,
    18,
    369],⟨areaIndex (2,5,8),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[370,
    17,
    368],⟨areaIndex (5,6,8),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[371,
    17,
    368],⟨areaIndex (5,7,8),true,(41699/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,7,8),true,(41699/125000)⟩,
    ⟨areaIndex (5,6,8),true,(329959/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329959/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(351369/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(372019/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(157697/500000)⟩,
    ⟨areaIndex (1,3,8),true,(170569/500000)⟩,
    ⟨areaIndex (1,3,5),true,(335517/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 23,[46,
    389,
    14,
    395,
    396],⟨areaIndex (0,3,8),true,(184051/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[47,
    390,
    15,
    396,
    456],⟨areaIndex (3,4,7),true,(150273/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[15,
    397,
    453,
    0,
    382],⟨areaIndex (0,3,4),true,(189001/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[17,
    14,
    2,
    15,
    443],⟨areaIndex (0,3,5),true,(198463/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[18,
    4,
    16,
    393,
    444],⟨areaIndex (3,5,7),true,(31693/200000)⟩⟩,
    .regular ⟨.polynomial 26,[14,
    419,
    37,
    9,
    436],⟨areaIndex (1,5,6),true,(100801/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[38,
    7,
    420,
    409,
    424],⟨areaIndex (2,6,8),true,(94661/1000000)⟩⟩,
    .support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [45,
    416] ⟨areaIndex (2,3,6),true,(97321/1000000)⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,6),true,(97321/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(94661/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(100801/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(31693/200000)⟩,
    ⟨areaIndex (0,3,5),true,(198463/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(189001/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(150273/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(184051/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.support 38 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [16,
    431] ⟨areaIndex (1,2,3),true,(106563/1000000)⟩,
    .support 10 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    400] ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    .support 28 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    401] ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[474,
    414,
    39,
    473,
    25,
    421,
    6],⟨areaIndex (3,6,7),true,(8117/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[462,
    391,
    449,
    461,
    26,
    10,
    401],⟨areaIndex (3,7,9),true,(62621/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[457,
    385,
    450,
    36,
    482,
    7,
    427],⟨areaIndex (1,6,9),true,(93831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,5,7,true⟩,[458,
    386,
    451,
    37,
    26,
    388],⟨areaIndex (5,7,9),false,(324239/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[449,
    418,
    9,
    47,
    18,
    413,
    15],⟨areaIndex (6,7,8),true,(165371/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (6,7,8),true,(165371/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(324239/500000)⟩,
    ⟨areaIndex (1,6,9),true,(93831/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(62621/500000)⟩,
    ⟨areaIndex (3,6,7),true,(8117/62500)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    ⟨areaIndex (1,2,3),true,(106563/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[447,
    9,
    430,
    48,
    486,
    31,
    27],⟨areaIndex (0,5,6),true,(166999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[437,
    103,
    432,
    438,
    22,
    410,
    4],⟨areaIndex (3,6,9),true,(25713/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[430,
    2,
    432,
    433,
    42,
    28,
    455],⟨areaIndex (0,6,9),true,(1311/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[413,
    398,
    407,
    412,
    15,
    473,
    30],⟨areaIndex (0,5,9),true,(156277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[414,
    399,
    408,
    413,
    27,
    442,
    24],⟨areaIndex (1,5,9),true,(18603/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[415,
    400,
    409,
    414,
    13,
    426,
    14],⟨areaIndex (2,6,9),true,(94067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[416,
    401,
    410,
    415,
    17,
    407,
    22],⟨areaIndex (5,7,9),true,(147593/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[417,
    402,
    411,
    416,
    11,
    109,
    7],⟨areaIndex (6,7,9),true,(13589/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (6,7,9),true,(13589/100000)⟩,
    ⟨areaIndex (5,7,9),true,(147593/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(94067/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(18603/100000)⟩,
    ⟨areaIndex (0,5,9),true,(156277/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(1311/10000)⟩,
    ⟨areaIndex (3,6,9),true,(25713/200000)⟩,
    ⟨areaIndex (0,5,6),true,(166999/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 11,[7,
    486,
    427],⟨areaIndex (0,2,5),true,(352999/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[484,
    467,
    13],⟨areaIndex (0,3,7),true,(9871/31250)⟩⟩,
    .regular ⟨.polynomial 13,[9,
    468,
    403],⟨areaIndex (0,5,7),true,(352999/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[464,
    7,
    399],⟨areaIndex (0,5,8),true,(342277/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[470,
    9,
    4],⟨areaIndex (0,7,9),true,(35999/100000)⟩⟩,
    .regular ⟨.polynomial 29,[23,
    61,
    432],⟨areaIndex (1,2,5),true,(312687/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[62,
    16,
    8],⟨areaIndex (1,2,9),true,(9587/31250)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    458,
    21],⟨areaIndex (1,3,5),true,(167763/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,3,5),true,(167763/500000)⟩,
    ⟨areaIndex (1,2,9),true,(9587/31250)⟩,
    ⟨areaIndex (1,2,5),true,(312687/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(35999/100000)⟩,
    ⟨areaIndex (0,5,8),true,(342277/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(352999/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(9871/31250)⟩,
    ⟨areaIndex (0,2,5),true,(352999/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 17,[443,
    11,
    404],⟨areaIndex (1,5,8),true,(37203/100000)⟩⟩,
    .regular ⟨.polynomial 18,[448,
    447,
    17],⟨areaIndex (1,7,8),true,(351371/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[406,
    11,
    403],⟨areaIndex (5,7,8),true,(333593/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[32,
    424,
    9,
    430,
    431],⟨areaIndex (0,3,8),true,(46013/250000)⟩⟩,
    .regular ⟨.polynomial 8,[10,
    8,
    0,
    9,
    476],⟨areaIndex (0,3,5),true,(39693/200000)⟩⟩,
    .regular ⟨.polynomial 25,[11,
    2,
    10,
    426,
    477],⟨areaIndex (3,5,7),true,(79233/500000)⟩⟩,
    .regular ⟨.polynomial 39,[29,
    427,
    44,
    448,
    445],⟨areaIndex (1,3,7),true,(94581/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[9,
    453,
    71,
    6,
    470],⟨areaIndex (1,5,6),true,(25201/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,5,6),true,(25201/250000)⟩,
    ⟨areaIndex (1,3,7),true,(94581/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(79233/500000)⟩,
    ⟨areaIndex (0,3,5),true,(39693/200000)⟩,
    ⟨areaIndex (0,3,8),true,(46013/250000)⟩,
    ⟨areaIndex (5,7,8),true,(333593/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(351371/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(37203/100000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.support 27 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [28,
    449] ⟨areaIndex (2,3,6),true,(48661/500000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[485,
    413,
    478,
    21,
    510,
    1,
    455],⟨areaIndex (1,6,9),true,(11729/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[480,
    18,
    23,
    484,
    515,
    474,
    11],⟨areaIndex (1,2,6),true,(118887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,8,false⟩,[477,
    446,
    3,
    0,
    9,
    441,
    8],⟨areaIndex (6,7,8),true,(41343/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[475,
    37,
    458,
    1,
    514,
    19,
    16],⟨areaIndex (0,5,6),true,(167/1000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,1,5,true⟩,[476,
    38,
    459,
    2,
    15,
    12],⟨areaIndex (1,5,6),true,(20161/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,2,8,true⟩,[477,
    39,
    460,
    3,
    477],⟨areaIndex (2,6,8),false,(64419/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[441,
    426,
    435,
    440,
    10,
    501,
    19],⟨areaIndex (0,5,9),true,(78139/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,5,9),true,(78139/500000)⟩,
    ⟨areaIndex (2,6,8),false,(64419/125000)⟩,
    ⟨areaIndex (1,5,6),true,(20161/200000)⟩,
    ⟨areaIndex (0,5,6),true,(167/1000)⟩,
    ⟨areaIndex (6,7,8),true,(41343/250000)⟩,
    ⟨areaIndex (1,2,6),true,(118887/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(11729/125000)⟩,
    ⟨areaIndex (2,3,6),true,(48661/500000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[442,
    427,
    436,
    441,
    16,
    470,
    15],⟨areaIndex (1,5,9),true,(93017/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[443,
    428,
    437,
    442,
    11,
    434,
    14],⟨areaIndex (5,7,9),true,(73797/500000)⟩⟩,
    .regular ⟨.polynomial 40,[509,
    512,
    9],⟨areaIndex (0,2,3),true,(141661/500000)⟩⟩,
    .regular ⟨.polynomial 11,[6,
    513,
    454],⟨areaIndex (0,2,5),true,(353/1000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    494,
    429],⟨areaIndex (0,5,7),true,(353/1000)⟩⟩,
    .regular ⟨.polynomial 14,[490,
    5,
    425],⟨areaIndex (0,5,8),true,(171139/500000)⟩⟩,
    .regular ⟨.polynomial 41,[496,
    495,
    10],⟨areaIndex (0,7,8),true,(87843/250000)⟩⟩,
    .regular ⟨.polynomial 42,[476,
    12,
    460],⟨areaIndex (1,2,4),true,(304887/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (1,2,4),true,(304887/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(87843/250000)⟩,
    ⟨areaIndex (0,5,8),true,(171139/500000)⟩,
    ⟨areaIndex (0,5,7),true,(353/1000)⟩,
    ⟨areaIndex (0,2,5),true,(353/1000)⟩,
    ⟨areaIndex (0,2,3),true,(141661/500000)⟩,
    ⟨areaIndex (5,7,9),true,(73797/500000)⟩,
    ⟨areaIndex (1,5,9),true,(93017/500000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 29,[10,
    13,
    459],⟨areaIndex (1,2,5),true,(78173/250000)⟩⟩,
    .regular ⟨.polynomial 30,[14,
    15,
    35],⟨areaIndex (1,2,9),true,(153393/500000)⟩⟩,
    .regular ⟨.polynomial 16,[12,
    485,
    48],⟨areaIndex (1,3,5),true,(33553/100000)⟩⟩,
    .regular ⟨.polynomial 31,[486,
    17,
    41],⟨areaIndex (1,3,9),true,(315397/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[471,
    11,
    432],⟨areaIndex (1,5,8),true,(186017/500000)⟩⟩,
    .regular ⟨.polynomial 18,[476,
    475,
    17],⟨areaIndex (1,7,8),true,(87843/250000)⟩⟩,
    .regular ⟨.polynomial 43,[477,
    20,
    38],⟨areaIndex (1,7,9),true,(161361/500000)⟩⟩,
    .regular ⟨.polynomial 21,[435,
    13,
    432],⟨areaIndex (5,7,8),true,(166797/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (5,7,8),true,(166797/500000)⟩,
    ⟨areaIndex (1,7,9),true,(161361/500000)⟩,
    ⟨areaIndex (1,7,8),true,(87843/250000)⟩,
    ⟨areaIndex (1,5,8),true,(186017/500000)⟩,
    ⟨areaIndex (1,3,9),true,(315397/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(33553/100000)⟩,
    ⟨areaIndex (1,2,9),true,(153393/500000)⟩,
    ⟨areaIndex (1,2,5),true,(78173/250000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 22,[536,
    3,
    534,
    70,
    492],⟨areaIndex (0,1,8),true,(4381/31250)⟩⟩,
    .regular ⟨.polynomial 44,[14,
    460,
    62,
    473,
    520],⟨areaIndex (2,3,4),true,(137363/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[9,
    480,
    23,
    5,
    497],⟨areaIndex (1,5,6),true,(50403/500000)⟩⟩,
    .regular ⟨.polynomial 32,[24,
    68,
    481,
    470,
    485],⟨areaIndex (2,6,8),true,(47331/500000)⟩⟩,
    .regular ⟨.polynomial 36,[8,
    452,
    19,
    461,
    431],⟨areaIndex (1,4,9),true,(117287/1000000)⟩⟩,
    .support 38 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [11,
    492] ⟨areaIndex (1,2,3),true,(26641/250000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,6,false⟩,[514,
    442,
    507,
    22,
    532,
    472,
    23],⟨areaIndex (2,6,9),false,(6754/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[465,
    450,
    459,
    464,
    543,
    542,
    6],⟨areaIndex (0,1,9),true,(33649/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,1,9),true,(33649/250000)⟩,
    ⟨areaIndex (2,6,9),false,(6754/15625)⟩,
    ⟨areaIndex (1,2,3),true,(26641/250000)⟩,
    ⟨areaIndex (1,4,9),true,(117287/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(47331/500000)⟩,
    ⟨areaIndex (1,5,6),true,(50403/500000)⟩,
    ⟨areaIndex (2,3,4),true,(137363/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(4381/31250)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[466,
    451,
    460,
    465,
    13,
    494,
    11],⟨areaIndex (1,5,9),true,(37207/200000)⟩⟩,
    .regular ⟨.polynomial 45,[535,
    514,
    5],⟨areaIndex (0,2,8),true,(140331/500000)⟩⟩,
    .regular ⟨.polynomial 29,[7,
    31,
    477],⟨areaIndex (1,2,5),true,(312693/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[32,
    489,
    7],⟨areaIndex (1,2,8),true,(306549/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[9,
    503,
    66],⟨areaIndex (1,3,5),true,(335531/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[488,
    8,
    456],⟨areaIndex (1,4,8),true,(303287/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[11,
    493,
    455],⟨areaIndex (1,5,7),true,(143403/500000)⟩⟩,
    .regular ⟨.polynomial 17,[490,
    6,
    451],⟨areaIndex (1,5,8),true,(74407/200000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,5,8),true,(74407/200000)⟩,
    ⟨areaIndex (1,5,7),true,(143403/500000)⟩,
    ⟨areaIndex (1,4,8),true,(303287/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(335531/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(306549/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312693/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(140331/500000)⟩,
    ⟨areaIndex (1,5,9),true,(37207/200000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(1,7,8),6,0,9,true⟩,[492,
    36,
    494,
    495,
    8,
    51,
    517],⟨areaIndex (0,6,9),true,(131101/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[543,
    0,
    59],⟨areaIndex (0,2,9),true,(39771/125000)⟩⟩,
    .regular ⟨.polynomial 15,[524,
    1,
    58],⟨areaIndex (0,7,9),true,(359991/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,7,9),true,(359991/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(39771/125000)⟩,
    ⟨areaIndex (0,6,9),true,(131101/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def bounds : List Endpoint := state56

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage142Coordinates.final_holds S ht hg
  have hs := Context53.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed105 S ht hg hbox hs,
      seed104 S ht hg hbox hs,
      seed103 S ht hg hbox hs,
      seed102 S ht hg hbox hs,
      seed101 S ht hg hbox hs,
      seed100 S ht hg hbox hs,
      seed99 S ht hg hbox hs,
      seed98 S ht hg hbox hs,
      seed97 S ht hg hbox hs,
      seed96 S ht hg hbox hs,
      seed95 S ht hg hbox hs,
      seed94 S ht hg hbox hs,
      seed93 S ht hg hbox hs,
      seed92 S ht hg hbox hs,
      seed91 S ht hg hbox hs,
      seed90 S ht hg hbox hs,
      seed89 S ht hg hbox hs,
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
  exact h57

theorem bound10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,1,7),true,(63161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,4,9),false,(622051/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (4,6,9),false,(255019/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (6,7,8),false,(141727/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound239 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (7,8,9),false,(15143/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound260 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound266 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,5,6),false,(13407/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound278 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,5,9),false,(186737/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound551 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (4,7,9),false,(17301/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound728 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,4,7),true,(39423/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound758 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (4,6,7),false,(278697/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound759 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,6,7),false,(556033/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound762 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (6,7,9),false,(489863/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound768 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,6,8),true,(77569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound770 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,4,6),true,(77569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound781 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,5,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound783 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound787 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,2,4),true,(170569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound792 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,4,7),true,(188761/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound803 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,3,8),true,(170569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound810 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound812 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound817 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,4,7),true,(150273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,3,4),true,(189001/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound829 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound830 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound831 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,6,7),true,(8117/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound835 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,7,9),true,(62621/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound838 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,7,9),false,(324239/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound843 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,6,9),true,(25713/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound851 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (6,7,9),true,(13589/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound856 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,3,7),true,(9871/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound876 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,3,8),true,(46013/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound878 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (3,5,7),true,(79233/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound879 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,3,7),true,(94581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound882 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,3,6),true,(48661/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound885 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,6,9),true,(11729/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound887 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,6),true,(118887/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound889 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,5,6),true,(167/1000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound891 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,6,8),false,(64419/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound892 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,5,9),true,(78139/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound894 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,7,9),true,(73797/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound896 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,2,5),true,(353/1000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound897 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,5,7),true,(353/1000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound898 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,5,8),true,(171139/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound899 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,7,8),true,(87843/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound900 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,4),true,(304887/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound903 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,9),true,(153393/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound906 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,3,9),true,(315397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound910 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,7,8),true,(87843/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound911 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,7,9),true,(161361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound912 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (5,7,8),true,(166797/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound913 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,1,8),true,(4381/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound914 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,3,4),true,(137363/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound916 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,5,6),true,(50403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound917 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,6,8),true,(47331/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound918 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,4,9),true,(117287/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound920 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,3),true,(26641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound921 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (2,6,9),false,(6754/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound922 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,1,9),true,(33649/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound923 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,5,9),true,(37207/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound924 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,2,8),true,(140331/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound925 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,5),true,(312693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound926 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,2,8),true,(306549/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound927 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,3,5),true,(335531/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound928 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,4,8),true,(303287/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound929 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,5,7),true,(143403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound930 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (1,5,8),true,(74407/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound931 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,6,9),true,(131101/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound932 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,2,9),true,(39771/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound933 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) :
    (⟨areaIndex (0,7,9),true,(359991/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage142Areas
