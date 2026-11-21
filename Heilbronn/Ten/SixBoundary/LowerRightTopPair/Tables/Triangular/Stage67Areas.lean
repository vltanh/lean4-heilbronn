module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage66Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage67Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 67 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage67Areas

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
local notation "facts" => Context23.facts

theorem previous66 (hg : AllHold (SFact.Holds W) Context23.given) :
    AllHold (SFact.Holds W) Context23.given := by
  have hn : Context23.given.all (Context23.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(459788072219/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (459788072219/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),false,(7609247/25000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,5) true false [((1),[1,5]),
    ((-1),[0,1])] (7609247/25000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(766062499/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (766062499/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(151057/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound14 S ht (previous66 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(67251/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound16 S ht (previous66 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (1240599377/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(196127/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound26 S ht (previous66 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(7522422521/8000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (7522422521/8000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(103127/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound28 S ht (previous66 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(313439/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound30 S ht (previous66 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (210338265343/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(13444336789/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (13444336789/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(55571/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound40 S ht (previous66 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(486217/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound41 S ht (previous66 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound46 S ht (previous66 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(307787/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound50 S ht (previous66 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(160461/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound56 S ht (previous66 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(186401/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound68 S ht (previous66 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(156069/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound76 S ht (previous66 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound79 S ht (previous66 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(64673/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound84 S ht (previous66 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(54653/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound94 S ht (previous66 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(54521/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound97 S ht (previous66 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(521931/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (521931/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(156069/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound108 S ht (previous66 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),false,(713226589/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,6,8) false false [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7])] (713226589/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(102847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound118 S ht (previous66 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(64673/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound122 S ht (previous66 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(155579/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound128 S ht (previous66 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(77569/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound130 S ht (previous66 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(197591636531/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (197591636531/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,8) false false [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (2,5,8))).2

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(19023/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound154 S ht (previous66 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(332871/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound158 S ht (previous66 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound159 S ht (previous66 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(546217951069/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,6,8) false false [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])] (546217951069/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(121787/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound210 S ht (previous66 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound217 S ht (previous66 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(100477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound222 S ht (previous66 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(70919/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound226 S ht (previous66 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage66Areas.bound229 S ht (previous66 hg)

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage67Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(70919/500000)⟩,
    ⟨areaIndex (5,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (5,6,9),true,(100477/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,6,9),true,(121787/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(546217951069/1000000000000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),false,(820897/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(332871/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(19023/125000)⟩,
    ⟨areaIndex (2,5,8),false,(1)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(197591636531/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(77569/500000)⟩,
    ⟨areaIndex (2,3,5),true,(155579/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(64673/500000)⟩,
    ⟨areaIndex (1,6,9),true,(102847/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(713226589/1000000000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,7),true,(156069/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,5),false,(521931/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(54521/100000)⟩,
    ⟨areaIndex (1,3,8),true,(54653/500000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,2,9),true,(64673/500000)⟩,
    ⟨areaIndex (1,2,6),false,(541239/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(156069/500000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(186401/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,8),true,(160461/500000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(307787/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(486217/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(55571/500000)⟩,
    ⟨areaIndex (0,3,8),false,(13444336789/20000000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(210338265343/250000000000)⟩,
    ⟨areaIndex (0,3,4),true,(313439/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(103127/500000)⟩,
    ⟨areaIndex (0,2,8),false,(7522422521/8000000000)⟩,
    ⟨areaIndex (0,2,8),true,(196127/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,4),false,(1240599377/1562500000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(67251/500000)⟩,
    ⟨areaIndex (0,1,9),true,(151057/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(766062499/1000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),false,(7609247/25000000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(459788072219/1000000000000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨8,0,1,5,9⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (1,2,5,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,5,6,7)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (2,5,8,9)
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .affine (3,5,8,9)
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .affine (5,7,8,9)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨1,2,3,5,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨5,1,2,6,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨1,3,5,7,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨8,1,3,5,7⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def terms13 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation14 : Relation := .affine (0,4,6,9)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,5,6,8)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,5,6,9)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (2,4,8,9)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨9,1,5,6,8⟩
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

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

def relation20 : Relation := .affine (0,3,4,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨8,1,3,4,5⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,8,9)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,4,6,8)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,5,6,9)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨9,0,1,5,8⟩
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def terms28 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause28 : Clause := [(terms28.index facts).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause29 : Clause := [(terms29.index facts).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .affine (0,1,8,9)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def terms31 : SignedPoly := [((1),[(0,1,8),
    (0,3,8)]),
    ((-1023/1000),[(0,1,8)]),
    ((1023/1000),[(0,1,3)])]
def clause31 : Clause := [(terms31.index facts).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause32 : Clause := [(terms32.index facts).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .affine (1,6,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (4,7,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .fan (1,5,8) 6
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def terms36 : SignedPoly := [((1),[(1,6,8),
    (3,6,8)]),
    ((1023/1000),[(1,6,8)]),
    ((1023/1000),[(1,3,6)])]
def clause36 : Clause := [(terms36.index facts).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .affine (1,3,5,6)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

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
    clause37]

def steps0 : List Step := [.regular ⟨.polynomial 0,[85,
    38,
    57],⟨areaIndex (0,1,9),false,(580063/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[63,
    39,
    58,
    44,
    86],⟨areaIndex (5,8,9),true,(123071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,0,2,true⟩,[87,
    40,
    59,
    86,
    93,
    78],⟨areaIndex (0,2,9),false,(175177/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,0,4,false⟩,[88,
    41,
    60,
    87,
    92,
    68],⟨areaIndex (0,4,9),false,(26707/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,0,5,false⟩,[89,
    42,
    61,
    88,
    91,
    65],⟨areaIndex (0,5,9),false,(17433/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,1,4,false⟩,[90,
    43,
    62,
    89,
    95,
    51],⟨areaIndex (1,4,9),false,(133033/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,1,5,false⟩,[91,
    44,
    63,
    90,
    94,
    48],⟨areaIndex (1,5,9),false,(74591/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,3,4,true⟩,[3,
    17,
    66,
    75,
    80,
    28],⟨areaIndex (3,4,6),false,(594017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6),false,(594017/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(74591/100000)⟩,
    ⟨areaIndex (1,4,9),false,(133033/200000)⟩,
    ⟨areaIndex (0,5,9),false,(17433/25000)⟩,
    ⟨areaIndex (0,4,9),false,(26707/40000)⟩,
    ⟨areaIndex (0,2,9),false,(175177/250000)⟩,
    ⟨areaIndex (5,8,9),true,(123071/1000000)⟩,
    ⟨areaIndex (0,1,9),false,(580063/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,4,9,false⟩,[4,
    18,
    67,
    76,
    4],⟨areaIndex (4,6,9),false,(19267/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[4,
    14,
    68,
    72,
    100,
    64,
    61],⟨areaIndex (1,2,6),true,(127073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[5,
    15,
    69,
    73,
    96,
    54,
    49],⟨areaIndex (1,6,7),true,(127073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[52,
    12,
    49,
    51,
    67,
    47,
    45],⟨areaIndex (2,3,9),true,(50551/500000)⟩⟩,
    .regular ⟨.polynomial 2,[57,
    2,
    42],⟨areaIndex (1,2,5),true,(313073/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[58,
    2,
    19],⟨areaIndex (1,5,7),true,(313073/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[39,
    42,
    12],⟨areaIndex (2,5,8),true,(73651/200000)⟩⟩,
    .regular ⟨.polynomial 5,[30,
    33,
    13],⟨areaIndex (3,5,8),true,(309071/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,8),true,(309071/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(73651/200000)⟩,
    ⟨areaIndex (1,5,7),true,(313073/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(313073/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(50551/500000)⟩,
    ⟨areaIndex (1,6,7),true,(127073/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127073/1000000)⟩,
    ⟨areaIndex (4,6,9),false,(19267/40000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 6,[14,
    19,
    16],⟨areaIndex (5,7,8),true,(357909/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[92,
    38,
    81,
    5,
    86],⟨areaIndex (2,4,9),true,(2069/20000)⟩⟩,
    .regular ⟨.polynomial 8,[74,
    61,
    5,
    67,
    69],⟨areaIndex (1,2,8),true,(51027/500000)⟩⟩,
    .regular ⟨.polynomial 9,[64,
    4,
    62,
    49,
    73],⟨areaIndex (5,6,8),true,(27139/200000)⟩⟩,
    .regular ⟨.polynomial 10,[70,
    63,
    69,
    6,
    71],⟨areaIndex (1,7,8),true,(51027/500000)⟩⟩,
    .regular ⟨.polynomial 11,[64,
    37,
    0,
    5,
    25],⟨areaIndex (1,3,8),true,(2201/20000)⟩⟩,
    .regular ⟨.polynomial 12,[59,
    38,
    57,
    6,
    55],⟨areaIndex (3,5,7),true,(109347/1000000)⟩⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [8,
    42] ⟨areaIndex (2,3,5),true,(79087/500000)⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,5),true,(79087/500000)⟩,
    ⟨areaIndex (3,5,7),true,(109347/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(2201/20000)⟩,
    ⟨areaIndex (1,7,8),true,(51027/500000)⟩,
    ⟨areaIndex (5,6,8),true,(27139/200000)⟩,
    ⟨areaIndex (1,2,8),true,(51027/500000)⟩,
    ⟨areaIndex (2,4,9),true,(2069/20000)⟩,
    ⟨areaIndex (5,7,8),true,(357909/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[103,
    54,
    87,
    102,
    94,
    12,
    42],⟨areaIndex (3,6,9),true,(24089/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[104,
    55,
    88,
    103,
    89,
    7,
    36],⟨areaIndex (4,6,9),true,(121803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[21,
    31,
    85,
    89,
    117,
    13,
    78],⟨areaIndex (1,2,6),true,(63599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[22,
    32,
    86,
    90,
    113,
    13,
    66],⟨areaIndex (1,6,7),true,(63599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[50,
    36,
    43,
    49,
    4,
    60,
    13],⟨areaIndex (2,5,9),true,(6149/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[51,
    37,
    44,
    50,
    49,
    43,
    9],⟨areaIndex (5,6,9),true,(20123/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[52,
    38,
    45,
    51,
    7,
    43,
    13],⟨areaIndex (5,7,9),true,(143169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[50,
    29,
    46,
    49,
    87,
    18,
    12],⟨areaIndex (1,2,9),true,(16189/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,9),true,(16189/125000)⟩,
    ⟨areaIndex (5,7,9),true,(143169/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(20123/200000)⟩,
    ⟨areaIndex (2,5,9),true,(6149/40000)⟩,
    ⟨areaIndex (1,6,7),true,(63599/500000)⟩,
    ⟨areaIndex (1,2,6),true,(63599/500000)⟩,
    ⟨areaIndex (4,6,9),true,(121803/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(24089/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[51,
    30,
    47,
    50,
    82,
    18,
    11],⟨areaIndex (1,7,9),true,(16189/125000)⟩⟩,
    .regular ⟨.polynomial 14,[101,
    92,
    7],⟨areaIndex (0,4,9),true,(307803/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[97,
    94,
    14],⟨areaIndex (0,5,8),true,(64339/200000)⟩⟩,
    .regular ⟨.polynomial 2,[80,
    8,
    65],⟨areaIndex (1,2,5),true,(156599/500000)⟩⟩,
    .regular ⟨.polynomial 3,[81,
    8,
    42],⟨areaIndex (1,5,7),true,(156599/500000)⟩⟩,
    .regular ⟨.polynomial 16,[82,
    77,
    7],⟨areaIndex (1,5,9),true,(148231/500000)⟩⟩,
    .regular ⟨.polynomial 17,[63,
    20,
    46],⟨areaIndex (2,4,8),true,(5789/20000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    10,
    37],⟨areaIndex (2,5,8),true,(92449/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,8),true,(92449/250000)⟩,
    ⟨areaIndex (2,4,8),true,(5789/20000)⟩,
    ⟨areaIndex (1,5,9),true,(148231/500000)⟩,
    ⟨areaIndex (1,5,7),true,(156599/500000)⟩,
    ⟨areaIndex (1,2,5),true,(156599/500000)⟩,
    ⟨areaIndex (0,5,8),true,(64339/200000)⟩,
    ⟨areaIndex (0,4,9),true,(307803/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(16189/125000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 6,[38,
    9,
    40],⟨areaIndex (5,7,8),true,(8981/25000)⟩⟩,
    .regular ⟨.polynomial 1,[6,
    79,
    98,
    84,
    126],⟨areaIndex (5,8,9),true,(24633/200000)⟩⟩,
    .regular ⟨.polynomial 7,[117,
    63,
    8,
    30,
    111],⟨areaIndex (2,4,9),true,(51727/500000)⟩⟩,
    .regular ⟨.polynomial 8,[99,
    86,
    7,
    21,
    94],⟨areaIndex (1,2,8),true,(102309/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[89,
    4,
    87,
    74,
    98],⟨areaIndex (5,6,8),true,(33973/250000)⟩⟩,
    .regular ⟨.polynomial 10,[95,
    88,
    23,
    8,
    96],⟨areaIndex (1,7,8),true,(102309/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[89,
    62,
    0,
    30,
    50],⟨areaIndex (1,3,8),true,(5507/50000)⟩⟩,
    .regular ⟨.polynomial 18,[9,
    48,
    85,
    17,
    49],⟨areaIndex (1,6,9),true,(102919/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,9),true,(102919/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(5507/50000)⟩,
    ⟨areaIndex (1,7,8),true,(102309/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(33973/250000)⟩,
    ⟨areaIndex (1,2,8),true,(102309/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(51727/500000)⟩,
    ⟨areaIndex (5,8,9),true,(24633/200000)⟩,
    ⟨areaIndex (5,7,8),true,(8981/25000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 12,[24,
    64,
    83,
    32,
    81],⟨areaIndex (3,5,7),true,(54979/500000)⟩⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    71] ⟨areaIndex (2,3,4),true,(141933/1000000)⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [10,
    69] ⟨areaIndex (2,3,5),true,(39709/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[130,
    81,
    114,
    129,
    125,
    1,
    75],⟨areaIndex (3,4,6),true,(127447/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[131,
    82,
    115,
    130,
    18,
    9,
    63],⟨areaIndex (4,6,9),true,(60903/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,0,8,true⟩,[49,
    0,
    112,
    121,
    118,
    110],⟨areaIndex (0,6,8),false,(535129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,2,4,true⟩,[50,
    1,
    113,
    122,
    135,
    11],⟨areaIndex (2,4,6),false,(558387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[50,
    25,
    114,
    118,
    146,
    19,
    23],⟨areaIndex (1,2,6),true,(31809/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,2,6),true,(31809/250000)⟩,
    ⟨areaIndex (2,4,6),false,(558387/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(535129/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(60903/500000)⟩,
    ⟨areaIndex (3,4,6),true,(127447/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(39709/250000)⟩,
    ⟨areaIndex (2,3,4),true,(141933/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(54979/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[51,
    26,
    115,
    119,
    142,
    19,
    23],⟨areaIndex (1,6,7),true,(31809/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[79,
    65,
    72,
    78,
    6,
    89,
    17],⟨areaIndex (2,5,9),true,(77059/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[80,
    66,
    73,
    79,
    78,
    72,
    13],⟨areaIndex (5,6,9),true,(2013/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[81,
    67,
    74,
    80,
    10,
    72,
    18],⟨areaIndex (5,7,9),true,(35879/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[79,
    18,
    75,
    78,
    116,
    24,
    16],⟨areaIndex (1,2,9),true,(129573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[80,
    19,
    76,
    79,
    111,
    24,
    15],⟨areaIndex (1,7,9),true,(129573/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[130,
    134,
    10],⟨areaIndex (0,3,4),true,(313447/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[131,
    122,
    10],⟨areaIndex (0,4,9),true,(153903/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,9),true,(153903/500000)⟩,
    ⟨areaIndex (0,3,4),true,(313447/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(129573/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(129573/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(35879/250000)⟩,
    ⟨areaIndex (5,6,9),true,(2013/20000)⟩,
    ⟨areaIndex (2,5,9),true,(77059/500000)⟩,
    ⟨areaIndex (1,6,7),true,(31809/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 15,[127,
    124,
    19],⟨areaIndex (0,5,8),true,(80473/250000)⟩⟩,
    .regular ⟨.polynomial 2,[110,
    9,
    95],⟨areaIndex (1,2,5),true,(78309/250000)⟩⟩,
    .regular ⟨.polynomial 3,[111,
    9,
    72],⟨areaIndex (1,5,7),true,(78309/250000)⟩⟩,
    .regular ⟨.polynomial 16,[112,
    19,
    8],⟨areaIndex (1,5,9),true,(296569/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[93,
    25,
    76],⟨areaIndex (2,4,8),true,(144727/500000)⟩⟩,
    .regular ⟨.polynomial 4,[94,
    11,
    27],⟨areaIndex (2,5,8),true,(370283/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[85,
    88,
    28],⟨areaIndex (3,5,8),true,(61833/200000)⟩⟩,
    .regular ⟨.polynomial 6,[29,
    11,
    71],⟨areaIndex (5,7,8),true,(359681/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,7,8),true,(359681/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(61833/200000)⟩,
    ⟨areaIndex (2,5,8),true,(370283/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(144727/500000)⟩,
    ⟨areaIndex (1,5,9),true,(296569/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(78309/250000)⟩,
    ⟨areaIndex (1,2,5),true,(78309/250000)⟩,
    ⟨areaIndex (0,5,8),true,(80473/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 1,[7,
    110,
    129,
    115,
    157],⟨areaIndex (5,8,9),true,(123189/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[9,
    88,
    130,
    94,
    80],⟨areaIndex (0,3,9),true,(111147/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[130,
    117,
    8,
    27,
    125],⟨areaIndex (1,2,8),true,(102343/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[120,
    5,
    118,
    105,
    129],⟨areaIndex (5,6,8),true,(67977/500000)⟩⟩,
    .regular ⟨.polynomial 22,[29,
    88,
    119,
    99,
    95],⟨areaIndex (1,4,8),true,(174391/500000)⟩⟩,
    .regular ⟨.polynomial 10,[127,
    120,
    30,
    10,
    128],⟨areaIndex (1,7,8),true,(102343/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[121,
    94,
    0,
    7,
    82],⟨areaIndex (1,3,8),true,(110163/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    80,
    117,
    20,
    81],⟨areaIndex (1,6,9),true,(25739/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,6,9),true,(25739/250000)⟩,
    ⟨areaIndex (1,3,8),true,(110163/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(102343/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(174391/500000)⟩,
    ⟨areaIndex (5,6,8),true,(67977/500000)⟩,
    ⟨areaIndex (1,2,8),true,(102343/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(111147/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(123189/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 12,[29,
    96,
    115,
    9,
    113],⟨areaIndex (3,5,7),true,(13767/125000)⟩⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [12,
    103] ⟨areaIndex (2,3,4),true,(28387/200000)⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    101] ⟨areaIndex (2,3,5),true,(31809/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[162,
    113,
    146,
    161,
    20,
    1,
    107],⟨areaIndex (3,4,6),true,(15931/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[79,
    25,
    143,
    147,
    175,
    18,
    23],⟨areaIndex (1,2,6),true,(509/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[80,
    26,
    144,
    148,
    171,
    18,
    23],⟨areaIndex (1,6,7),true,(509/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,8,true⟩,[140,
    116,
    131,
    1,
    9,
    17,
    98],⟨areaIndex (4,6,8),true,(9427/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[129,
    14,
    125,
    19,
    137,
    6,
    103],⟨areaIndex (3,7,9),true,(94593/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9),true,(94593/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(9427/62500)⟩,
    ⟨areaIndex (1,6,7),true,(509/4000)⟩,
    ⟨areaIndex (1,2,6),true,(509/4000)⟩,
    ⟨areaIndex (3,4,6),true,(15931/125000)⟩,
    ⟨areaIndex (2,3,5),true,(31809/200000)⟩,
    ⟨areaIndex (2,3,4),true,(28387/200000)⟩,
    ⟨areaIndex (3,5,7),true,(13767/125000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[110,
    96,
    103,
    109,
    5,
    120,
    18],⟨areaIndex (2,5,9),true,(77121/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[111,
    97,
    104,
    110,
    109,
    103,
    13],⟨areaIndex (5,6,9),true,(50331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[112,
    98,
    105,
    111,
    9,
    103,
    18],⟨areaIndex (5,7,9),true,(71813/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[110,
    18,
    106,
    109,
    147,
    25,
    16],⟨areaIndex (1,2,9),true,(8099/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[111,
    19,
    107,
    110,
    142,
    25,
    14],⟨areaIndex (1,7,9),true,(8099/62500)⟩⟩,
    .regular ⟨.polynomial 20,[161,
    165,
    9],⟨areaIndex (0,3,4),true,(39181/125000)⟩⟩,
    .regular ⟨.polynomial 23,[151,
    20,
    109],⟨areaIndex (0,3,8),true,(297147/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[163,
    155,
    8],⟨areaIndex (0,4,8),true,(5263/15625)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,8),true,(5263/15625)⟩,
    ⟨areaIndex (0,3,8),true,(297147/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(39181/125000)⟩,
    ⟨areaIndex (1,7,9),true,(8099/62500)⟩,
    ⟨areaIndex (1,2,9),true,(8099/62500)⟩,
    ⟨areaIndex (5,7,9),true,(71813/500000)⟩,
    ⟨areaIndex (5,6,9),true,(50331/500000)⟩,
    ⟨areaIndex (2,5,9),true,(77121/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 15,[159,
    156,
    20],⟨areaIndex (0,5,8),true,(160977/500000)⟩⟩,
    .regular ⟨.polynomial 25,[160,
    156,
    7],⟨areaIndex (0,5,9),true,(143331/500000)⟩⟩,
    .regular ⟨.polynomial 2,[143,
    13,
    128],⟨areaIndex (1,2,5),true,(1253/4000)⟩⟩,
    .regular ⟨.polynomial 3,[144,
    13,
    105],⟨areaIndex (1,5,7),true,(1253/4000)⟩⟩,
    .regular ⟨.polynomial 16,[145,
    20,
    10],⟨areaIndex (1,5,9),true,(148309/500000)⟩⟩,
    .regular ⟨.polynomial 4,[126,
    12,
    28],⟨areaIndex (2,5,8),true,(370431/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[117,
    120,
    29],⟨areaIndex (3,5,8),true,(309189/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[30,
    12,
    103],⟨areaIndex (5,7,8),true,(71963/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,8),true,(71963/200000)⟩,
    ⟨areaIndex (3,5,8),true,(309189/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(370431/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(148309/500000)⟩,
    ⟨areaIndex (1,5,7),true,(1253/4000)⟩,
    ⟨areaIndex (1,2,5),true,(1253/4000)⟩,
    ⟨areaIndex (0,5,9),true,(143331/500000)⟩,
    ⟨areaIndex (0,5,8),true,(160977/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 1,[7,
    142,
    161,
    147,
    189],⟨areaIndex (5,8,9),true,(123197/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[7,
    143,
    162,
    4,
    107],⟨areaIndex (0,1,9),true,(151181/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[42,
    18,
    164,
    127,
    175],⟨areaIndex (4,7,9),true,(5971/62500)⟩⟩,
    .regular ⟨.polynomial 8,[163,
    150,
    8,
    28,
    158],⟨areaIndex (1,2,8),true,(6397/62500)⟩⟩,
    .regular ⟨.polynomial 9,[153,
    6,
    151,
    138,
    162],⟨areaIndex (5,6,8),true,(135973/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[159,
    152,
    30,
    9,
    160],⟨areaIndex (1,7,8),true,(6397/62500)⟩⟩,
    .regular ⟨.polynomial 11,[153,
    126,
    0,
    7,
    114],⟨areaIndex (1,3,8),true,(110169/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[10,
    112,
    149,
    21,
    113],⟨areaIndex (1,6,9),true,(102971/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,6,9),true,(102971/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(110169/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(6397/62500)⟩,
    ⟨areaIndex (5,6,8),true,(135973/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(6397/62500)⟩,
    ⟨areaIndex (4,7,9),true,(5971/62500)⟩,
    ⟨areaIndex (0,1,9),true,(151181/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(123197/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 12,[29,
    128,
    147,
    9,
    145],⟨areaIndex (3,5,7),true,(110191/1000000)⟩⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    132] ⟨areaIndex (2,3,5),true,(39777/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,5,false⟩,[199,
    152,
    171,
    8,
    194,
    15,
    143],⟨areaIndex (2,5,9),false,(685301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,4,7,false⟩,[111,
    62,
    174,
    183,
    181,
    8],⟨areaIndex (4,6,7),false,(615859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[111,
    26,
    175,
    179,
    207,
    17,
    24],⟨areaIndex (1,2,6),true,(127253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[112,
    27,
    176,
    180,
    203,
    17,
    24],⟨areaIndex (1,6,7),true,(127253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[140,
    126,
    133,
    139,
    4,
    150,
    16],⟨areaIndex (2,5,9),true,(154279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[141,
    127,
    134,
    140,
    139,
    133,
    10],⟨areaIndex (5,6,9),true,(20133/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,9),true,(20133/200000)⟩,
    ⟨areaIndex (2,5,9),true,(154279/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(127253/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127253/1000000)⟩,
    ⟨areaIndex (4,6,7),false,(615859/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(685301/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(39777/250000)⟩,
    ⟨areaIndex (3,5,7),true,(110191/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[142,
    128,
    135,
    141,
    7,
    133,
    16],⟨areaIndex (5,7,9),true,(7183/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[140,
    16,
    136,
    139,
    177,
    22,
    13],⟨areaIndex (1,2,9),true,(32397/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[141,
    17,
    137,
    140,
    172,
    22,
    12],⟨areaIndex (1,7,9),true,(32397/250000)⟩⟩,
    .regular ⟨.polynomial 15,[186,
    183,
    14],⟨areaIndex (0,5,8),true,(321973/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[187,
    183,
    4],⟨areaIndex (0,5,9),true,(57333/200000)⟩⟩,
    .regular ⟨.polynomial 2,[170,
    8,
    155],⟨areaIndex (1,2,5),true,(313253/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[171,
    8,
    132],⟨areaIndex (1,5,7),true,(313253/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[172,
    15,
    7],⟨areaIndex (1,5,9),true,(74159/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,5,9),true,(74159/250000)⟩,
    ⟨areaIndex (1,5,7),true,(313253/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(313253/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(57333/200000)⟩,
    ⟨areaIndex (0,5,8),true,(321973/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(32397/250000)⟩,
    ⟨areaIndex (1,2,9),true,(32397/250000)⟩,
    ⟨areaIndex (5,7,9),true,(7183/50000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 4,[153,
    9,
    23],⟨areaIndex (2,5,8),true,(92619/250000)⟩⟩,
    .regular ⟨.polynomial 5,[144,
    147,
    24],⟨areaIndex (3,5,8),true,(309197/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[25,
    9,
    130],⟨areaIndex (5,7,8),true,(359857/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[7,
    169,
    188,
    174,
    216],⟨areaIndex (5,8,9),true,(123199/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[7,
    170,
    189,
    4,
    134],⟨areaIndex (0,1,9),true,(151187/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[189,
    176,
    7,
    22,
    184],⟨areaIndex (1,2,8),true,(51177/500000)⟩⟩,
    .regular ⟨.polynomial 9,[179,
    5,
    177,
    164,
    188],⟨areaIndex (5,6,8),true,(135979/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[185,
    178,
    24,
    8,
    186],⟨areaIndex (1,7,8),true,(51177/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,7,8),true,(51177/500000)⟩,
    ⟨areaIndex (5,6,8),true,(135979/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(51177/500000)⟩,
    ⟨areaIndex (0,1,9),true,(151187/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(123199/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(359857/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(309197/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(92619/250000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 11,[179,
    152,
    0,
    6,
    140],⟨areaIndex (1,3,8),true,(110171/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[9,
    138,
    175,
    17,
    139],⟨areaIndex (1,6,9),true,(102977/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[24,
    154,
    173,
    8,
    171],⟨areaIndex (3,5,7),true,(1722/15625)⟩⟩,
    .support 28 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [13,
    186] ⟨areaIndex (1,2,4),true,(19179/125000)⟩,
    .support 29 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [13,
    187] ⟨areaIndex (1,4,7),true,(19179/125000)⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    160] ⟨areaIndex (2,3,5),true,(19891/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,4,false⟩,[227,
    180,
    199,
    9,
    224,
    2,
    173],⟨areaIndex (2,4,9),false,(311979/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,4,7,true⟩,[228,
    181,
    200,
    10,
    210,
    2,
    152],⟨areaIndex (4,7,9),false,(267071/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,7,9),false,(267071/500000)⟩,
    ⟨areaIndex (2,4,9),false,(311979/500000)⟩,
    ⟨areaIndex (2,3,5),true,(19891/125000)⟩,
    ⟨areaIndex (1,4,7),true,(19179/125000)⟩,
    ⟨areaIndex (1,2,4),true,(19179/125000)⟩,
    ⟨areaIndex (3,5,7),true,(1722/15625)⟩,
    ⟨areaIndex (1,6,9),true,(102977/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(110171/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[139,
    24,
    203,
    207,
    235,
    18,
    22],⟨areaIndex (1,2,6),true,(63627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[140,
    25,
    204,
    208,
    231,
    18,
    22],⟨areaIndex (1,6,7),true,(63627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[188,
    14,
    184,
    18,
    196,
    7,
    162],⟨areaIndex (3,7,9),true,(473/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[169,
    155,
    162,
    168,
    5,
    179,
    18],⟨areaIndex (2,5,9),true,(154291/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[170,
    156,
    163,
    169,
    168,
    162,
    13],⟨areaIndex (5,6,9),true,(50333/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[171,
    157,
    164,
    170,
    10,
    162,
    18],⟨areaIndex (5,7,9),true,(14367/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[169,
    18,
    165,
    168,
    206,
    24,
    16],⟨areaIndex (1,2,9),true,(129589/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[208,
    18,
    189],⟨areaIndex (0,1,8),true,(337187/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,8),true,(337187/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(129589/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(14367/100000)⟩,
    ⟨areaIndex (5,6,9),true,(50333/500000)⟩,
    ⟨areaIndex (2,5,9),true,(154291/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(473/5000)⟩,
    ⟨areaIndex (1,6,7),true,(63627/500000)⟩,
    ⟨areaIndex (1,2,6),true,(63627/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 15,[215,
    212,
    17],⟨areaIndex (0,5,8),true,(321979/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[216,
    212,
    4],⟨areaIndex (0,5,9),true,(143333/500000)⟩⟩,
    .regular ⟨.polynomial 2,[199,
    9,
    184],⟨areaIndex (1,2,5),true,(156627/500000)⟩⟩,
    .regular ⟨.polynomial 3,[200,
    9,
    161],⟨areaIndex (1,5,7),true,(156627/500000)⟩⟩,
    .regular ⟨.polynomial 16,[201,
    18,
    7],⟨areaIndex (1,5,9),true,(296643/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[182,
    9,
    25],⟨areaIndex (2,5,8),true,(37049/100000)⟩⟩,
    .regular ⟨.polynomial 5,[173,
    176,
    26],⟨areaIndex (3,5,8),true,(309199/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[27,
    9,
    159],⟨areaIndex (5,7,8),true,(359869/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,7,8),true,(359869/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(309199/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(37049/100000)⟩,
    ⟨areaIndex (1,5,9),true,(296643/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(156627/500000)⟩,
    ⟨areaIndex (1,2,5),true,(156627/500000)⟩,
    ⟨areaIndex (0,5,9),true,(143333/500000)⟩,
    ⟨areaIndex (0,5,8),true,(321979/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 1,[7,
    198,
    217,
    203,
    245],⟨areaIndex (5,8,9),true,(77/625)⟩⟩,
    .regular ⟨.polynomial 26,[7,
    199,
    218,
    4,
    163],⟨areaIndex (0,1,9),true,(151189/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[98,
    15,
    220,
    183,
    231],⟨areaIndex (4,7,9),true,(95541/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[219,
    206,
    8,
    26,
    214],⟨areaIndex (1,2,8),true,(20471/200000)⟩⟩,
    .regular ⟨.polynomial 22,[27,
    176,
    207,
    187,
    183],⟨areaIndex (1,4,8),true,(348787/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[215,
    208,
    28,
    9,
    216],⟨areaIndex (1,7,8),true,(20471/200000)⟩⟩,
    .regular ⟨.polynomial 18,[9,
    167,
    204,
    17,
    168],⟨areaIndex (1,6,9),true,(102979/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[25,
    183,
    202,
    8,
    200],⟨areaIndex (3,5,7),true,(110213/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,7),true,(110213/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(102979/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(20471/200000)⟩,
    ⟨areaIndex (1,4,8),true,(348787/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(20471/200000)⟩,
    ⟨areaIndex (4,7,9),true,(95541/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(151189/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(77/625)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.support 31 ⟨areaIndex (0,1,8),areaIndex (0,3,8),areaIndex (0,1,3),(1023/1000)⟩ [16,
    239] ⟨areaIndex (0,1,3),true,(5781/50000)⟩,
    .support 32 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [4,
    191] ⟨areaIndex (1,3,4),true,(17103/100000)⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    189] ⟨areaIndex (2,3,5),true,(79567/500000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[193,
    179,
    186,
    192,
    0,
    203,
    13],⟨areaIndex (2,5,9),true,(77147/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[194,
    180,
    187,
    193,
    4,
    185,
    12],⟨areaIndex (5,7,9),true,(143673/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[230,
    11,
    211],⟨areaIndex (0,1,8),true,(337189/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[219,
    7,
    25],⟨areaIndex (1,5,9),true,(59329/200000)⟩⟩,
    .regular ⟨.polynomial 33,[213,
    8,
    176],⟨areaIndex (1,6,8),true,(288979/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,6,8),true,(288979/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(59329/200000)⟩,
    ⟨areaIndex (0,1,8),true,(337189/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(143673/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(77147/500000)⟩,
    ⟨areaIndex (2,3,5),true,(79567/500000)⟩,
    ⟨areaIndex (1,3,4),true,(17103/100000)⟩,
    ⟨areaIndex (0,1,3),true,(5781/50000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 4,[201,
    4,
    15],⟨areaIndex (2,5,8),true,(185247/500000)⟩⟩,
    .regular ⟨.polynomial 5,[192,
    195,
    16],⟨areaIndex (3,5,8),true,(773/2500)⟩⟩,
    .regular ⟨.polynomial 34,[186,
    15,
    178],⟨areaIndex (4,7,8),true,(281541/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    6,
    179],⟨areaIndex (5,7,8),true,(359873/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[222,
    225,
    4],⟨areaIndex (5,6,8),false,(618021/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[226,
    4,
    224,
    211,
    235],⟨areaIndex (5,6,8),true,(135981/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[225,
    198,
    16,
    4,
    186],⟨areaIndex (1,3,8),true,(27543/250000)⟩⟩,
    .regular ⟨.polynomial 12,[12,
    199,
    218,
    5,
    216],⟨areaIndex (3,5,7),true,(55107/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,7),true,(55107/500000)⟩,
    ⟨areaIndex (1,3,8),true,(27543/250000)⟩,
    ⟨areaIndex (5,6,8),true,(135981/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(618021/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(359873/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(281541/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(773/2500)⟩,
    ⟨areaIndex (2,5,8),true,(185247/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.support 36 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    201] ⟨areaIndex (1,3,6),true,(67341/500000)⟩,
    .support 13 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [8,
    204] ⟨areaIndex (2,3,5),true,(4973/31250)⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,3,5,true⟩,[228,
    4,
    10,
    231,
    237,
    8],⟨areaIndex (3,5,6),false,(142171/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[209,
    195,
    202,
    208,
    1,
    219,
    10],⟨areaIndex (2,5,9),true,(19287/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[210,
    196,
    203,
    209,
    4,
    201,
    8],⟨areaIndex (5,7,9),true,(71837/500000)⟩⟩,
    .regular ⟨.polynomial 15,[252,
    249,
    7],⟨areaIndex (0,5,8),true,(321981/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[235,
    5,
    210],⟨areaIndex (1,3,5),true,(160341/500000)⟩⟩,
    .regular ⟨.polynomial 4,[216,
    3,
    30],⟨areaIndex (2,5,8),true,(5789/15625)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,8),true,(5789/15625)⟩,
    ⟨areaIndex (1,3,5),true,(160341/500000)⟩,
    ⟨areaIndex (0,5,8),true,(321981/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(71837/500000)⟩,
    ⟨areaIndex (2,5,9),true,(19287/125000)⟩,
    ⟨areaIndex (3,5,6),false,(142171/250000)⟩,
    ⟨areaIndex (2,3,5),true,(4973/31250)⟩,
    ⟨areaIndex (1,3,6),true,(67341/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 6,[31,
    3,
    192],⟨areaIndex (5,7,8),true,(179937/500000)⟩⟩,
    .regular ⟨.polynomial 12,[7,
    209,
    228,
    15,
    226],⟨areaIndex (3,5,7),true,(22043/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[216,
    202,
    209,
    215,
    0,
    207,
    1],⟨areaIndex (5,7,9),true,(5747/40000)⟩⟩,
    .regular ⟨.polynomial 6,[34,
    0,
    195],⟨areaIndex (5,7,8),true,(2879/8000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,7,8),true,(2879/8000)⟩,
    ⟨areaIndex (5,7,9),true,(5747/40000)⟩,
    ⟨areaIndex (3,5,7),true,(22043/200000)⟩,
    ⟨areaIndex (5,7,8),true,(179937/500000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def bounds : List Endpoint := state24

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage67Coordinates.final_holds S ht hg
  have hs := Context23.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed91 S ht hg hbox hs,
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
  exact h25

theorem bound16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,3),true,(67251/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,8),true,(196127/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,9),true,(103127/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,9),false,(54521/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,6,8),true,(332871/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound159 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound238 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,1,9),false,(580063/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound242 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,9),false,(175177/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,9),false,(26707/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound247 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,9),false,(133033/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound248 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,5,9),false,(74591/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound258 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,4,6),false,(594017/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound260 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,9),false,(19267/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound267 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,3,9),true,(50551/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound292 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,6,9),true,(24089/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound327 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,4,9),true,(51727/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,6,8),false,(535129/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound351 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,4,6),false,(558387/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,9),true,(153903/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound383 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,4,8),true,(144727/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,9),true,(111147/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound410 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,3,4),true,(28387/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound421 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,8),true,(9427/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound439 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,4),true,(39181/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound440 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,8),true,(297147/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound441 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,8),true,(5263/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound474 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,5,9),false,(685301/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound476 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,7),false,(615859/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound522 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,7),true,(19179/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound524 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,4,9),false,(311979/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound525 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,7,9),false,(267071/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound527 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,6),true,(63627/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound538 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,9),true,(129589/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound544 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,9),true,(143333/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound545 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,5),true,(156627/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound547 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,5,7),true,(156627/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound555 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,8,9),true,(77/625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound557 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,1,9),true,(151189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound558 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,7,9),true,(95541/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound559 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,8),true,(20471/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound561 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,8),true,(348787/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,1,3),true,(5781/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound567 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,4),true,(17103/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound578 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,1,8),true,(337189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound581 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,5,9),true,(59329/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound582 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,6,8),true,(288979/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound584 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,5,8),true,(773/2500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound585 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,7,8),true,(281541/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound587 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,6,8),false,(618021/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound590 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,8),true,(27543/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound592 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,6),true,(67341/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound593 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,3,5),true,(4973/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound595 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,5,6),false,(142171/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound599 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,5,9),true,(19287/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound601 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,8),true,(321981/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound602 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,5),true,(160341/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound603 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,5,8),true,(5789/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound608 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,7,8),true,(2879/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage67Areas
