module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 103 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Areas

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
local notation "facts" => Context33.facts

theorem previous102 (hg : AllHold (SFact.Holds W) Context33.given) :
    AllHold (SFact.Holds W) Context33.given := by
  have hn : Context33.given.all (Context33.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(72159451/125000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (72159451/125000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound20 S ht (previous102 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(40171339971/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (40171339971/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound28 S ht (previous102 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound36 S ht (previous102 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(110657/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (110657/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound46 S ht (previous102 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(1023/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound52 S ht (previous102 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(308673/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound66 S ht (previous102 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(44101264107/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (44101264107/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound68 S ht (previous102 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(61477/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound72 S ht (previous102 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(98044571667/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (98044571667/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound82 S ht (previous102 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(572054313537/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (572054313537/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound84 S ht (previous102 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(98050622589/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (98050622589/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(311431/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound94 S ht (previous102 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(72686277397/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (72686277397/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(1551/5000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound96 S ht (previous102 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(314189/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound102 S ht (previous102 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(886077/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (886077/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(53363125179/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (53363125179/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(3163/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound136 S ht (previous102 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(100929/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage102Areas.bound138 S ht (previous102 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage103Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(100929/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(3163/31250)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),false,(53363125179/62500000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(886077/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(314189/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(1551/5000)⟩,
    ⟨areaIndex (1,3,8),false,(72686277397/125000000000)⟩,
    ⟨areaIndex (1,3,8),true,(311431/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(98050622589/250000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,9),true,(61277/200000)⟩,
    ⟨areaIndex (1,2,8),false,(572054313537/1000000000000)⟩,
    ⟨areaIndex (1,2,8),true,(61277/200000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,3),false,(98044571667/250000000000)⟩,
    ⟨areaIndex (1,2,3),true,(61477/500000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(43633/125000)⟩,
    ⟨areaIndex (0,7,8),false,(44101264107/62500000000)⟩,
    ⟨areaIndex (0,7,8),true,(308673/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(1023/8000)⟩,
    ⟨areaIndex (0,4,7),true,(43633/125000)⟩,
    ⟨areaIndex (0,3,7),false,(110657/250000)⟩,
    ⟨areaIndex (0,3,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,9),true,(2511/8000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(40171339971/62500000000)⟩,
    ⟨areaIndex (0,2,5),true,(2511/8000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(72159451/125000000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,1,3,7,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨2,1,3,7,9⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def terms4 : SignedPoly := [((-1),[(0,1,3),
    (0,3,7)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(0,1,7)])]
def clause4 : Clause := [(terms4.index facts).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms5 : SignedPoly := [((1),[(1,3,8),
    (0,1,3)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(0,3,8)])]
def clause5 : Clause := [(terms5.index facts).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms6 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause6 : Clause := [(terms6.index facts).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation7 : Relation := .affine (0,2,5,6)
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .affine (0,2,6,9)
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,3,6,7)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,6,7,8)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,6,7,9)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,2,6,8)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,3,6,8)
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,3,6,9)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨7,0,1,2,3⟩
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨7,0,2,3,9⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨3,1,2,7,9⟩
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,2,6,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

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
    clause18]

def steps0 : List Step := [.regular ⟨.polynomial 0,[30,
    8,
    20,
    14,
    25],⟨areaIndex (2,4,7),true,(96553/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[31,
    14,
    30,
    15,
    32],⟨areaIndex (2,7,8),true,(96657/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    7,
    26,
    16,
    27],⟨areaIndex (2,3,8),true,(51501/500000)⟩⟩,
    .regular ⟨.polynomial 3,[33,
    15,
    30,
    17,
    34],⟨areaIndex (2,7,9),true,(96589/1000000)⟩⟩,
    .support 4 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [55,
    45] ⟨areaIndex (0,1,7),true,(158283/1000000)⟩,
    .support 5 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [29,
    55] ⟨areaIndex (0,3,8),true,(135691/1000000)⟩,
    .support 6 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [35,
    29] ⟨areaIndex (1,2,3),true,(13223/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[53,
    18,
    46,
    52,
    49,
    21,
    13],⟨areaIndex (3,6,7),true,(7759/62500)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,7),true,(7759/62500)⟩,
    ⟨areaIndex (1,2,3),true,(13223/100000)⟩,
    ⟨areaIndex (0,3,8),true,(135691/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(158283/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(96589/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(51501/500000)⟩,
    ⟨areaIndex (2,7,8),true,(96657/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(96553/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[54,
    19,
    47,
    53,
    48,
    7,
    10],⟨areaIndex (4,6,7),true,(130757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[55,
    20,
    48,
    54,
    45,
    7,
    10],⟨areaIndex (6,7,8),true,(124933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[56,
    21,
    49,
    55,
    44,
    6,
    10],⟨areaIndex (6,7,9),true,(32691/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,8,true⟩,[52,
    3,
    48,
    54,
    5,
    47],⟨areaIndex (0,6,8),true,(23341/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[47,
    2,
    0,
    49,
    64,
    42,
    41],⟨areaIndex (1,2,6),true,(121123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[41,
    23,
    30,
    0,
    62,
    60,
    51],⟨areaIndex (0,5,6),true,(32227/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[42,
    24,
    31,
    1,
    62,
    58,
    47],⟨areaIndex (0,6,9),true,(32227/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[34,
    6,
    33,
    36,
    37,
    22,
    19],⟨areaIndex (3,6,9),true,(125051/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,9),true,(125051/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(32227/250000)⟩,
    ⟨areaIndex (0,5,6),true,(32227/250000)⟩,
    ⟨areaIndex (1,2,6),true,(121123/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(23341/250000)⟩,
    ⟨areaIndex (6,7,9),true,(32691/250000)⟩,
    ⟨areaIndex (6,7,8),true,(124933/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130757/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[31,
    5,
    32,
    34,
    40,
    21,
    19],⟨areaIndex (3,6,8),true,(126453/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    62,
    28],⟨areaIndex (0,2,5),true,(78727/250000)⟩⟩,
    .regular ⟨.polynomial 8,[63,
    3,
    27],⟨areaIndex (0,2,9),true,(78727/250000)⟩⟩,
    .regular ⟨.polynomial 9,[62,
    56,
    11],⟨areaIndex (0,3,7),true,(4846/15625)⟩⟩,
    .regular ⟨.polynomial 10,[57,
    8,
    10],⟨areaIndex (0,7,8),true,(311297/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[58,
    6,
    10],⟨areaIndex (0,7,9),true,(11021/31250)⟩⟩,
    .regular ⟨.polynomial 12,[9,
    39,
    32],⟨areaIndex (1,2,8),true,(307123/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[49,
    40,
    6],⟨areaIndex (1,3,8),true,(312453/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,8),true,(312453/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(307123/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(11021/31250)⟩,
    ⟨areaIndex (0,7,8),true,(311297/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(4846/15625)⟩,
    ⟨areaIndex (0,2,9),true,(78727/250000)⟩,
    ⟨areaIndex (0,2,5),true,(78727/250000)⟩,
    ⟨areaIndex (3,6,8),true,(126453/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 14,[50,
    40,
    8],⟨areaIndex (1,3,9),true,(311051/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[20,
    39,
    5,
    55,
    50],⟨areaIndex (0,2,7),true,(55537/500000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    30,
    4,
    40,
    67],⟨areaIndex (2,7,9),true,(97437/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[57,
    24,
    4,
    41,
    58],⟨areaIndex (2,7,8),true,(19451/200000)⟩⟩,
    .regular ⟨.polynomial 2,[21,
    33,
    4,
    42,
    53],⟨areaIndex (2,3,8),true,(26361/250000)⟩⟩,
    .regular ⟨.polynomial 17,[22,
    33,
    4,
    43,
    54],⟨areaIndex (2,3,9),true,(105111/1000000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [6,
    80] ⟨areaIndex (0,3,8),true,(17017/125000)⟩,
    .support 6 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [8,
    54] ⟨areaIndex (1,2,3),true,(132549/1000000)⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,3),true,(132549/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(17017/125000)⟩,
    ⟨areaIndex (2,3,9),true,(105111/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(26361/250000)⟩,
    ⟨areaIndex (2,7,8),true,(19451/200000)⟩,
    ⟨areaIndex (2,7,9),true,(97437/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(55537/500000)⟩,
    ⟨areaIndex (1,3,9),true,(311051/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[78,
    43,
    18,
    77,
    12,
    46,
    38],⟨areaIndex (3,6,7),true,(124419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[79,
    44,
    19,
    78,
    12,
    5,
    34],⟨areaIndex (6,7,8),true,(125439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[80,
    45,
    20,
    79,
    12,
    7,
    34],⟨areaIndex (6,7,9),true,(65731/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,8,true⟩,[76,
    2,
    72,
    78,
    4,
    14],⟨areaIndex (0,6,8),true,(94009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[71,
    2,
    0,
    73,
    88,
    66,
    13],⟨areaIndex (1,2,6),true,(121221/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[65,
    47,
    54,
    0,
    86,
    19,
    75],⟨areaIndex (0,5,6),true,(32269/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[66,
    48,
    55,
    1,
    86,
    19,
    71],⟨areaIndex (0,6,9),true,(32269/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[54,
    4,
    55,
    57,
    15,
    44,
    42],⟨areaIndex (3,6,8),true,(126789/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,8),true,(126789/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(32269/250000)⟩,
    ⟨areaIndex (0,5,6),true,(32269/250000)⟩,
    ⟨areaIndex (1,2,6),true,(121221/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(94009/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(65731/500000)⟩,
    ⟨areaIndex (6,7,8),true,(125439/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(124419/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 7,[2,
    85,
    51],⟨areaIndex (0,2,5),true,(78769/250000)⟩⟩,
    .regular ⟨.polynomial 9,[84,
    78,
    8],⟨areaIndex (0,3,7),true,(310419/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[79,
    6,
    8],⟨areaIndex (0,7,8),true,(4882/15625)⟩⟩,
    .regular ⟨.polynomial 11,[80,
    4,
    8],⟨areaIndex (0,7,9),true,(176769/500000)⟩⟩,
    .regular ⟨.polynomial 12,[7,
    61,
    54],⟨areaIndex (1,2,8),true,(307221/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[8,
    61,
    54],⟨areaIndex (1,2,9),true,(307221/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[72,
    63,
    6],⟨areaIndex (1,3,8),true,(312789/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[77,
    18,
    2,
    61,
    78],⟨areaIndex (2,7,8),true,(48929/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,7,8),true,(48929/500000)⟩,
    ⟨areaIndex (1,3,8),true,(312789/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(307221/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(307221/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(176769/500000)⟩,
    ⟨areaIndex (0,7,8),true,(4882/15625)⟩,
    ⟨areaIndex (0,3,7),true,(310419/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(78769/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 2,[16,
    53,
    1,
    62,
    73],⟨areaIndex (2,3,8),true,(105599/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[79,
    19,
    3,
    63,
    80],⟨areaIndex (2,7,9),true,(97779/1000000)⟩⟩,
    .support 5 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [3,
    100] ⟨areaIndex (0,3,8),true,(136283/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[97,
    62,
    13,
    96,
    9,
    65,
    57],⟨areaIndex (3,6,7),true,(62229/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[98,
    63,
    14,
    97,
    9,
    4,
    53],⟨areaIndex (6,7,8),true,(3929/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[99,
    64,
    15,
    98,
    9,
    3,
    53],⟨areaIndex (6,7,9),true,(131657/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,8,true⟩,[95,
    2,
    91,
    97,
    3,
    11],⟨areaIndex (0,6,8),true,(47141/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[90,
    2,
    0,
    92,
    107,
    85,
    10],⟨areaIndex (1,2,6),true,(60617/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,2,6),true,(60617/500000)⟩,
    ⟨areaIndex (0,6,8),true,(47141/500000)⟩,
    ⟨areaIndex (6,7,9),true,(131657/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(3929/31250)⟩,
    ⟨areaIndex (3,6,7),true,(62229/500000)⟩,
    ⟨areaIndex (0,3,8),true,(136283/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(97779/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(105599/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[84,
    66,
    73,
    0,
    105,
    15,
    94],⟨areaIndex (0,5,6),true,(129103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[72,
    3,
    73,
    75,
    10,
    62,
    60],⟨areaIndex (3,6,8),true,(126891/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[1,
    103,
    69],⟨areaIndex (0,2,5),true,(315103/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[102,
    96,
    7],⟨areaIndex (0,3,7),true,(155229/500000)⟩⟩,
    .regular ⟨.polynomial 10,[97,
    5,
    7],⟨areaIndex (0,7,8),true,(31301/100000)⟩⟩,
    .regular ⟨.polynomial 12,[5,
    78,
    71],⟨areaIndex (1,2,8),true,(153617/500000)⟩⟩,
    .regular ⟨.polynomial 13,[88,
    79,
    4],⟨areaIndex (1,3,8),true,(312891/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[93,
    14,
    1,
    77,
    94],⟨areaIndex (2,7,8),true,(97897/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,7,8),true,(97897/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(312891/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(153617/500000)⟩,
    ⟨areaIndex (0,7,8),true,(31301/100000)⟩,
    ⟨areaIndex (0,3,7),true,(155229/500000)⟩,
    ⟨areaIndex (0,2,5),true,(315103/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(126891/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(129103/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.support 5 ⟨areaIndex (1,3,8),areaIndex (0,1,3),areaIndex (0,3,8),(1023/1000)⟩ [1,
    114] ⟨areaIndex (0,3,8),true,(136327/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[111,
    76,
    8,
    110,
    5,
    79,
    71],⟨areaIndex (3,6,7),true,(7779/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[112,
    77,
    9,
    111,
    5,
    2,
    67],⟨areaIndex (6,7,8),true,(125817/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,8,true⟩,[108,
    1,
    104,
    110,
    2,
    6],⟨areaIndex (0,6,8),true,(94409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[103,
    1,
    0,
    105,
    120,
    98,
    6],⟨areaIndex (1,2,6),true,(24247/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[97,
    79,
    86,
    0,
    118,
    10,
    107],⟨areaIndex (0,5,6),true,(129107/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[113,
    107,
    4],⟨areaIndex (0,3,7),true,(4851/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[117,
    82,
    1,
    116,
    0,
    85,
    77],⟨areaIndex (3,6,7),true,(24893/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,6,7),true,(24893/200000)⟩,
    ⟨areaIndex (0,3,7),true,(4851/15625)⟩,
    ⟨areaIndex (0,5,6),true,(129107/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(24247/200000)⟩,
    ⟨areaIndex (0,6,8),true,(94409/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(125817/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(7779/62500)⟩,
    ⟨areaIndex (0,3,8),true,(136327/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 9,[115,
    109,
    0],⟨areaIndex (0,3,7),true,(62093/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,7),true,(62093/200000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def bounds : List Endpoint := state9

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage103Coordinates.final_holds S ht hg
  have hs := Context33.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed52 S ht hg hbox hs,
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
  exact h10

theorem bound560 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,3,7),true,(62093/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Areas
