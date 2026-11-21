module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage32Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 33 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Areas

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
local notation "facts" => Context11.facts

theorem previous32 (hg : AllHold (SFact.Holds W) Context11.given) :
    AllHold (SFact.Holds W) Context10.given := by
  have hn : Context10.given.all (Context11.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound20 S ht (previous32 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(14370062281/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (14370062281/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(105006146893/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (105006146893/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(43897334489/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (43897334489/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(38737/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound40 S ht (previous32 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(1975357159/3125000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (1975357159/3125000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),false,(384371228439/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,6) false false [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6])] (384371228439/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870724252351/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870724252351/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(297727/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound48 S ht (previous32 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(148249500141/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (148249500141/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(321355927757/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (321355927757/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(475022105379/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (475022105379/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(718371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (718371/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(718371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (718371/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound78 S ht (previous32 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(718371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (718371/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(475149200631/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (475149200631/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(138704960511/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (138704960511/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(8181875071/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (8181875071/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(358529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (358529/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound102 S ht (previous32 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(893193/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (893193/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(296719/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound104 S ht (previous32 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(205903/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (205903/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound116 S ht (previous32 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound124 S ht (previous32 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(193979538141/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (193979538141/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(183480279987/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (183480279987/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(120147900851/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (120147900851/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(279620999103/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (279620999103/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(5881/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound186 S ht (previous32 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(15487/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound188 S ht (previous32 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(217362732521/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (217362732521/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound204 S ht (previous32 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(140697/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound206 S ht (previous32 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(69585124753/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (69585124753/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(50067/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound224 S ht (previous32 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(142353/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound226 S ht (previous32 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(121319/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage32Areas.bound228 S ht (previous32 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given)
    (hbox : Box.Holds Stage33Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(121319/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(142353/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(50067/500000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),false,(69585124753/125000000000)⟩,
    ⟨areaIndex (4,6,8),true,(140697/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(217362732521/1000000000000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(15487/125000)⟩,
    ⟨areaIndex (3,6,8),true,(5881/40000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(279620999103/500000000000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(120147900851/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),false,(183480279987/500000000000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(193979538141/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(205903/250000)⟩,
    ⟨areaIndex (1,4,8),true,(296719/1000000)⟩,
    ⟨areaIndex (1,4,7),false,(893193/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,4,6),false,(358529/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(8181875071/12500000000)⟩,
    ⟨areaIndex (1,3,8),false,(138704960511/200000000000)⟩,
    ⟨areaIndex (1,3,7),false,(475149200631/1000000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,8),false,(718371/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),false,(718371/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(718371/1000000)⟩,
    ⟨areaIndex (1,2,3),false,(475022105379/1000000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),false,(321355927757/1000000000000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(148249500141/200000000000)⟩,
    ⟨areaIndex (0,4,8),true,(297727/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(870724252351/1000000000000)⟩,
    ⟨areaIndex (0,4,6),false,(384371228439/1000000000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(1975357159/3125000000)⟩,
    ⟨areaIndex (0,3,9),true,(38737/125000)⟩,
    ⟨areaIndex (0,3,8),false,(43897334489/62500000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(105006146893/125000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(14370062281/20000000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,2,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,3,8) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,3,9) 6
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (1,7,8) 6
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .fan (1,7,9) 6
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .fan (3,4,8) 9
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨1,0,4,6,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨7,1,2,3,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def terms13 : SignedPoly := [((1),[(4,5,8)]),
    ((-1),[(0,5,8)]),
    ((-279/625),[])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,5,0)) (ps := [9]) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(4,5,8)]),
    ((-1),[(2,5,8)]),
    ((-279/625),[])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (8,4,5,2)) (ps := [9]) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(5,6,8)]),
    ((1),[(4,5,8)]),
    ((-279/625),[])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (5,6,8,4)) (ps := [9]) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(5,7,8)]),
    ((1),[(4,5,8)]),
    ((-279/625),[])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (5,7,8,4)) (ps := [9]) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((-1),[(0,4,8),
    (4,6,8)]),
    ((1023/1000),[(0,4,8)]),
    ((-1023/1000),[(0,4,6)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 6) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause22 : Clause := [(terms22.index facts).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .affine (0,2,4,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,2,5,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,3,4,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,3,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (0,4,6,7)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (0,4,8,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,2,4,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,2,6,9)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,4,6)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,3,6,8)
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,4,6,8)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,4,8,9)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .affine (1,6,7,8)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (1,6,7,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (4,6,8,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨6,0,1,5,8⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨4,0,3,8,9⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨2,1,3,4,7⟩
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (1,4,6,7)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨0,1,4,6,8⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .affine (0,6,7,8)
def clause45 : Clause := [(relation45.index facts true).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel)

def relation46 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause47 : Clause := [(relation47.index facts false).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel)

def relation48 : Relation := .affine (0,3,5,6)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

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
    clause48]

def steps0 : List Step := [.regular ⟨.polynomial 0,[55,
    27,
    40],⟨areaIndex (1,2,9),true,(151057/500000)⟩⟩,
    .regular ⟨.polynomial 1,[53,
    18,
    42],⟨areaIndex (1,3,8),true,(13321/40000)⟩⟩,
    .regular ⟨.polynomial 2,[54,
    18,
    42],⟨areaIndex (1,3,9),true,(38737/125000)⟩⟩,
    .regular ⟨.polynomial 3,[45,
    5,
    44],⟨areaIndex (1,7,8),true,(88837/250000)⟩⟩,
    .regular ⟨.polynomial 4,[46,
    5,
    44],⟨areaIndex (1,7,9),true,(167157/500000)⟩⟩,
    .regular ⟨.polynomial 5,[27,
    26,
    9],⟨areaIndex (3,8,9),false,(4603/15625)⟩⟩,
    .regular ⟨.polynomial 6,[89,
    47,
    87,
    51,
    54],⟨areaIndex (0,1,8),true,(10109/100000)⟩⟩,
    .regular ⟨.polynomial 7,[88,
    14,
    74,
    48,
    68],⟨areaIndex (1,4,6),true,(108349/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,4,6),true,(108349/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(10109/100000)⟩,
    ⟨areaIndex (3,8,9),false,(4603/15625)⟩,
    ⟨areaIndex (1,7,9),true,(167157/500000)⟩,
    ⟨areaIndex (1,7,8),true,(88837/250000)⟩,
    ⟨areaIndex (1,3,9),true,(38737/125000)⟩,
    ⟨areaIndex (1,3,8),true,(13321/40000)⟩,
    ⟨areaIndex (1,2,9),true,(151057/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[78,
    12,
    67,
    29,
    2],⟨areaIndex (0,4,9),true,(12719/100000)⟩⟩,
    .regular ⟨.polynomial 9,[63,
    24,
    5,
    45,
    34],⟨areaIndex (1,3,7),true,(56813/500000)⟩⟩,
    .regular ⟨.polynomial 10,[65,
    17,
    51,
    42,
    58],⟨areaIndex (2,6,8),true,(14407/125000)⟩⟩,
    .regular ⟨.polynomial 11,[8,
    15,
    50,
    32,
    5],⟨areaIndex (1,4,9),true,(12719/100000)⟩⟩,
    .regular ⟨.polynomial 12,[50,
    27,
    48,
    35,
    46],⟨areaIndex (3,4,7),true,(24919/250000)⟩⟩,
    .regular ⟨.polynomial 13,[23],⟨areaIndex (0,5,8),true,(229037/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[24],⟨areaIndex (2,5,8),true,(229037/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[25],⟨areaIndex (5,6,8),true,(229037/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,8),true,(229037/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(229037/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(229037/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(24919/250000)⟩,
    ⟨areaIndex (1,4,9),true,(12719/100000)⟩,
    ⟨areaIndex (2,6,8),true,(14407/125000)⟩,
    ⟨areaIndex (1,3,7),true,(56813/500000)⟩,
    ⟨areaIndex (0,4,9),true,(12719/100000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 16,[26],⟨areaIndex (5,7,8),true,(229037/1000000)⟩⟩,
    .support 17 ⟨areaIndex (0,4,8),areaIndex (4,6,8),areaIndex (0,4,6),(1023/1000)⟩ [81,
    23] ⟨areaIndex (0,4,6),true,(67857/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    67] ⟨areaIndex (1,2,3),true,(108811/1000000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [26,
    41] ⟨areaIndex (3,4,6),true,(74599/500000)⟩,
    .support 20 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [50,
    42] ⟨areaIndex (2,3,4),true,(147929/1000000)⟩,
    .support 21 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [5,
    40] ⟨areaIndex (3,5,6),true,(103829/1000000)⟩,
    .support 22 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [7,
    41] ⟨areaIndex (2,3,5),true,(103829/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[92,
    39,
    83,
    95,
    108,
    4,
    22],⟨areaIndex (1,2,6),true,(31523/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,2,6),true,(31523/250000)⟩,
    ⟨areaIndex (2,3,5),true,(103829/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(103829/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(147929/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(74599/500000)⟩,
    ⟨areaIndex (1,2,3),true,(108811/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(67857/500000)⟩,
    ⟨areaIndex (5,7,8),true,(229037/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[93,
    40,
    84,
    96,
    104,
    14,
    19],⟨areaIndex (1,6,7),true,(131537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[90,
    33,
    87,
    7,
    95,
    46,
    39],⟨areaIndex (3,6,9),true,(24789/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[89,
    30,
    85,
    17,
    107,
    18,
    67],⟨areaIndex (1,6,9),true,(3797/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[84,
    59,
    19,
    3,
    25,
    62,
    50],⟨areaIndex (3,6,8),true,(156721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[85,
    60,
    20,
    4,
    24,
    54,
    33],⟨areaIndex (6,7,8),true,(159611/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[85,
    57,
    72,
    5,
    76,
    60,
    40],⟨areaIndex (4,6,7),true,(124617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[86,
    58,
    73,
    6,
    18,
    59,
    39],⟨areaIndex (4,6,9),true,(48713/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[87,
    59,
    74,
    7,
    26,
    55,
    34],⟨areaIndex (6,7,9),true,(31373/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (6,7,9),true,(31373/250000)⟩,
    ⟨areaIndex (4,6,9),true,(48713/500000)⟩,
    ⟨areaIndex (4,6,7),true,(124617/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(159611/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(156721/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(3797/40000)⟩,
    ⟨areaIndex (3,6,9),true,(24789/200000)⟩,
    ⟨areaIndex (1,6,7),true,(131537/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[85,
    21,
    73,
    8,
    115,
    110,
    96],⟨areaIndex (0,4,6),true,(76507/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[86,
    22,
    74,
    9,
    115,
    110,
    19],⟨areaIndex (0,5,6),true,(18061/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[84,
    6,
    75,
    86,
    113,
    104,
    93],⟨areaIndex (0,6,9),true,(24417/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[79,
    39,
    74,
    23,
    25,
    22,
    50],⟨areaIndex (3,7,9),true,(48041/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[58,
    40,
    49,
    57,
    120,
    119,
    29],⟨areaIndex (0,1,9),true,(18913/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[59,
    41,
    50,
    58,
    14,
    70,
    22],⟨areaIndex (2,5,9),true,(6071/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[60,
    42,
    51,
    59,
    75,
    70,
    27],⟨areaIndex (2,6,9),true,(48653/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[61,
    43,
    52,
    60,
    17,
    51,
    23],⟨areaIndex (5,6,9),true,(6071/50000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,9),true,(6071/50000)⟩,
    ⟨areaIndex (2,6,9),true,(48653/500000)⟩,
    ⟨areaIndex (2,5,9),true,(6071/50000)⟩,
    ⟨areaIndex (0,1,9),true,(18913/200000)⟩,
    ⟨areaIndex (3,7,9),true,(48041/500000)⟩,
    ⟨areaIndex (0,6,9),true,(24417/200000)⟩,
    ⟨areaIndex (0,5,6),true,(18061/125000)⟩,
    ⟨areaIndex (0,4,6),true,(76507/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[62,
    44,
    53,
    61,
    60,
    51,
    23],⟨areaIndex (5,7,9),true,(29831/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,3,false⟩,[47,
    41,
    45,
    10,
    20,
    78,
    76],⟨areaIndex (2,3,9),true,(3193/31250)⟩⟩,
    .regular ⟨.polynomial 23,[9,
    117,
    74],⟨areaIndex (0,2,4),true,(169507/500000)⟩⟩,
    .regular ⟨.polynomial 24,[9,
    118,
    71],⟨areaIndex (0,2,5),true,(41311/125000)⟩⟩,
    .regular ⟨.polynomial 25,[11,
    116,
    24],⟨areaIndex (0,3,4),true,(98803/250000)⟩⟩,
    .regular ⟨.polynomial 26,[117,
    10,
    19],⟨areaIndex (0,3,9),true,(33903/100000)⟩⟩,
    .regular ⟨.polynomial 27,[13,
    108,
    16],⟨areaIndex (0,4,7),true,(370631/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[106,
    38,
    51],⟨areaIndex (0,4,8),true,(31319/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,8),true,(31319/100000)⟩,
    ⟨areaIndex (0,4,7),true,(370631/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(33903/100000)⟩,
    ⟨areaIndex (0,3,4),true,(98803/250000)⟩,
    ⟨areaIndex (0,2,5),true,(41311/125000)⟩,
    ⟨areaIndex (0,2,4),true,(169507/500000)⟩,
    ⟨areaIndex (2,3,9),true,(3193/31250)⟩,
    ⟨areaIndex (5,7,9),true,(29831/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[40,
    24,
    80],⟨areaIndex (1,2,4),true,(327441/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    22,
    10],⟨areaIndex (1,2,9),true,(318323/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[42,
    102,
    30],⟨areaIndex (1,3,4),true,(350547/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[103,
    92,
    23],⟨areaIndex (1,3,8),true,(342721/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[100,
    93,
    58],⟨areaIndex (1,4,8),false,(82221/100000)⟩⟩,
    .regular ⟨.polynomial 34,[92,
    41,
    57],⟨areaIndex (1,4,8),true,(31319/100000)⟩⟩,
    .regular ⟨.polynomial 35,[29,
    95,
    25],⟨areaIndex (1,7,8),true,(96037/250000)⟩⟩,
    .regular ⟨.polynomial 36,[30,
    28,
    23],⟨areaIndex (1,7,9),true,(175977/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,7,9),true,(175977/500000)⟩,
    ⟨areaIndex (1,7,8),true,(96037/250000)⟩,
    ⟨areaIndex (1,4,8),true,(31319/100000)⟩,
    ⟨areaIndex (1,4,8),false,(82221/100000)⟩,
    ⟨areaIndex (1,3,8),true,(342721/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(350547/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(318323/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(327441/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 37,[60,
    25,
    56],⟨areaIndex (4,6,8),true,(141713/500000)⟩⟩,
    .regular ⟨.polynomial 6,[140,
    98,
    138,
    3,
    105],⟨areaIndex (0,1,8),true,(52681/500000)⟩⟩,
    .regular ⟨.polynomial 7,[139,
    1,
    25,
    99,
    119],⟨areaIndex (1,4,6),true,(25261/200000)⟩⟩,
    .regular ⟨.polynomial 38,[140,
    43,
    25,
    100,
    120],⟨areaIndex (1,5,6),true,(108097/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[15,
    64,
    12,
    81,
    82],⟨areaIndex (0,4,9),true,(137083/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[12,
    97,
    115,
    40,
    119],⟨areaIndex (2,4,7),true,(23267/250000)⟩⟩,
    .regular ⟨.polynomial 9,[116,
    77,
    7,
    98,
    87],⟨areaIndex (1,3,7),true,(4837/40000)⟩⟩,
    .regular ⟨.polynomial 9,[117,
    78,
    8,
    99,
    114],⟨areaIndex (2,7,8),true,(93391/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,7,8),true,(93391/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(4837/40000)⟩,
    ⟨areaIndex (2,4,7),true,(23267/250000)⟩,
    ⟨areaIndex (0,4,9),true,(137083/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(108097/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(25261/200000)⟩,
    ⟨areaIndex (0,1,8),true,(52681/500000)⟩,
    ⟨areaIndex (4,6,8),true,(141713/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 10,[40,
    7,
    105,
    96,
    112],⟨areaIndex (2,6,8),true,(61901/500000)⟩⟩,
    .regular ⟨.polynomial 41,[14,
    69,
    11,
    86,
    87],⟨areaIndex (1,4,9),true,(3211/25000)⟩⟩,
    .regular ⟨.polynomial 12,[45,
    81,
    102,
    89,
    100],⟨areaIndex (3,4,7),true,(102341/1000000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    116] ⟨areaIndex (1,2,3),true,(114649/1000000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    90] ⟨areaIndex (3,4,6),true,(37569/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[145,
    97,
    35,
    144,
    23,
    27,
    87],⟨areaIndex (3,6,9),true,(12669/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[146,
    98,
    36,
    145,
    23,
    8,
    81],⟨areaIndex (4,6,7),true,(128949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[147,
    99,
    37,
    146,
    10,
    100,
    80],⟨areaIndex (4,6,9),true,(19741/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,9),true,(19741/200000)⟩,
    ⟨areaIndex (4,6,7),true,(128949/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(12669/100000)⟩,
    ⟨areaIndex (3,4,6),true,(37569/250000)⟩,
    ⟨areaIndex (1,2,3),true,(114649/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(102341/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(3211/25000)⟩,
    ⟨areaIndex (2,6,8),true,(61901/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[141,
    2,
    37,
    144,
    157,
    4,
    22],⟨areaIndex (1,2,6),true,(130331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[142,
    3,
    38,
    145,
    153,
    10,
    17],⟨areaIndex (1,6,7),true,(34123/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[139,
    3,
    136,
    41,
    28,
    95,
    38],⟨areaIndex (3,6,9),true,(129977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[138,
    79,
    134,
    14,
    156,
    16,
    116],⟨areaIndex (1,6,9),true,(48589/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,7,false⟩,[139,
    80,
    135,
    15,
    150,
    14,
    12],⟨areaIndex (2,7,9),true,(2327/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[134,
    109,
    18,
    4,
    25,
    112,
    100],⟨areaIndex (3,6,8),true,(159073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[135,
    110,
    19,
    5,
    23,
    14,
    83],⟨areaIndex (6,7,8),true,(82353/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[135,
    107,
    19,
    6,
    23,
    2,
    38],⟨areaIndex (6,7,9),true,(26271/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (6,7,9),true,(26271/200000)⟩,
    ⟨areaIndex (6,7,8),true,(82353/500000)⟩,
    ⟨areaIndex (3,6,8),true,(159073/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(2327/25000)⟩,
    ⟨areaIndex (1,6,9),true,(48589/500000)⟩,
    ⟨areaIndex (3,6,9),true,(129977/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(34123/250000)⟩,
    ⟨areaIndex (1,2,6),true,(130331/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[133,
    15,
    121,
    7,
    163,
    37,
    32],⟨areaIndex (0,4,6),true,(164797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[134,
    16,
    122,
    8,
    163,
    37,
    67],⟨areaIndex (0,5,6),true,(5937/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[132,
    4,
    123,
    134,
    45,
    36,
    141],⟨areaIndex (0,6,9),true,(2527/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[30,
    87,
    122,
    17,
    20,
    16,
    98],⟨areaIndex (3,7,9),true,(19443/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[106,
    88,
    97,
    105,
    168,
    167,
    26],⟨areaIndex (0,1,9),true,(2981/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[107,
    89,
    98,
    106,
    122,
    117,
    20],⟨areaIndex (2,6,9),true,(1237/12500)⟩⟩,
    .regular ⟨.polynomial 23,[5,
    161,
    118],⟨areaIndex (0,2,4),true,(350797/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[5,
    162,
    115],⟨areaIndex (0,2,5),true,(13377/40000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,5),true,(13377/40000)⟩,
    ⟨areaIndex (0,2,4),true,(350797/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(1237/12500)⟩,
    ⟨areaIndex (0,1,9),true,(2981/31250)⟩,
    ⟨areaIndex (3,7,9),true,(19443/200000)⟩,
    ⟨areaIndex (0,6,9),true,(2527/20000)⟩,
    ⟨areaIndex (0,5,6),true,(5937/40000)⟩,
    ⟨areaIndex (0,4,6),true,(164797/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 25,[7,
    160,
    19],⟨areaIndex (0,3,4),true,(408073/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[161,
    6,
    14],⟨areaIndex (0,3,9),true,(349327/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[9,
    152,
    19],⟨areaIndex (0,4,7),true,(193373/500000)⟩⟩,
    .regular ⟨.polynomial 28,[150,
    30,
    95],⟨areaIndex (0,4,8),true,(323083/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[33,
    19,
    124],⟨areaIndex (1,2,4),true,(87409/250000)⟩⟩,
    .regular ⟨.polynomial 30,[20,
    17,
    7],⟨areaIndex (1,2,9),true,(326469/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[35,
    146,
    25],⟨areaIndex (1,3,4),true,(369581/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[147,
    136,
    17],⟨areaIndex (1,3,8),true,(345073/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,3,8),true,(345073/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(369581/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(326469/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(87409/250000)⟩,
    ⟨areaIndex (0,4,8),true,(323083/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(193373/500000)⟩,
    ⟨areaIndex (0,3,9),true,(349327/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(408073/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 42,[37,
    22,
    25],⟨areaIndex (1,4,7),true,(195873/500000)⟩⟩,
    .regular ⟨.polynomial 34,[136,
    31,
    101],⟨areaIndex (1,4,8),true,(7861/25000)⟩⟩,
    .regular ⟨.polynomial 35,[24,
    139,
    19],⟨areaIndex (1,7,8),true,(197099/500000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    23,
    19],⟨areaIndex (1,7,9),true,(14601/40000)⟩⟩,
    .regular ⟨.polynomial 37,[104,
    28,
    100],⟨areaIndex (4,6,8),true,(56941/200000)⟩⟩,
    .regular ⟨.polynomial 6,[184,
    142,
    182,
    3,
    149],⟨areaIndex (0,1,8),true,(105687/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[183,
    1,
    21,
    143,
    150],⟨areaIndex (0,6,8),true,(116597/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[184,
    2,
    22,
    144,
    164],⟨areaIndex (1,4,6),true,(26017/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,4,6),true,(26017/200000)⟩,
    ⟨areaIndex (0,6,8),true,(116597/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(105687/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(56941/200000)⟩,
    ⟨areaIndex (1,7,9),true,(14601/40000)⟩,
    ⟨areaIndex (1,7,8),true,(197099/500000)⟩,
    ⟨areaIndex (1,4,8),true,(7861/25000)⟩,
    ⟨areaIndex (1,4,7),true,(195873/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 38,[185,
    88,
    22,
    145,
    165],⟨areaIndex (1,5,6),true,(109237/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[16,
    109,
    13,
    126,
    127],⟨areaIndex (0,4,9),true,(141487/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[13,
    142,
    160,
    85,
    164],⟨areaIndex (2,4,7),true,(97413/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[161,
    122,
    8,
    143,
    132],⟨areaIndex (1,3,7),true,(7717/62500)⟩⟩,
    .regular ⟨.polynomial 9,[162,
    123,
    9,
    144,
    159],⟨areaIndex (2,7,8),true,(47679/500000)⟩⟩,
    .regular ⟨.polynomial 10,[36,
    8,
    150,
    141,
    157],⟨areaIndex (2,6,8),true,(63809/500000)⟩⟩,
    .regular ⟨.polynomial 41,[15,
    114,
    12,
    131,
    132],⟨areaIndex (1,4,9),true,(26473/200000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    160] ⟨areaIndex (1,2,3),true,(117583/1000000)⟩]
def state13 : List Endpoint := [⟨areaIndex (1,2,3),true,(117583/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(26473/200000)⟩,
    ⟨areaIndex (2,6,8),true,(63809/500000)⟩,
    ⟨areaIndex (2,7,8),true,(47679/500000)⟩,
    ⟨areaIndex (1,3,7),true,(7717/62500)⟩,
    ⟨areaIndex (2,4,7),true,(97413/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(141487/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(109237/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    134] ⟨areaIndex (3,4,6),true,(75477/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[189,
    141,
    31,
    188,
    22,
    6,
    124],⟨areaIndex (4,6,7),true,(32983/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[190,
    142,
    32,
    189,
    8,
    143,
    123],⟨areaIndex (4,6,9),true,(3971/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[188,
    2,
    34,
    187,
    189,
    151,
    8],⟨areaIndex (2,6,7),true,(5843/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[185,
    41,
    33,
    188,
    201,
    4,
    22],⟨areaIndex (1,2,6),true,(66131/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[186,
    42,
    34,
    189,
    197,
    9,
    17],⟨areaIndex (1,6,7),true,(17389/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[183,
    4,
    180,
    37,
    28,
    139,
    34],⟨areaIndex (3,6,9),true,(33159/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[182,
    123,
    178,
    13,
    200,
    15,
    160],⟨areaIndex (1,6,9),true,(24413/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,6,9),true,(24413/250000)⟩,
    ⟨areaIndex (3,6,9),true,(33159/250000)⟩,
    ⟨areaIndex (1,6,7),true,(17389/125000)⟩,
    ⟨areaIndex (1,2,6),true,(66131/500000)⟩,
    ⟨areaIndex (2,6,7),true,(5843/62500)⟩,
    ⟨areaIndex (4,6,9),true,(3971/40000)⟩,
    ⟨areaIndex (4,6,7),true,(32983/250000)⟩,
    ⟨areaIndex (3,4,6),true,(75477/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,2,7,false⟩,[183,
    124,
    179,
    14,
    194,
    13,
    11],⟨areaIndex (2,7,9),true,(94003/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[178,
    153,
    17,
    4,
    25,
    156,
    144],⟨areaIndex (3,6,8),true,(79939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[179,
    154,
    18,
    5,
    23,
    13,
    127],⟨areaIndex (6,7,8),true,(10491/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[179,
    151,
    18,
    6,
    26,
    16,
    134],⟨areaIndex (4,6,7),true,(66173/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[180,
    152,
    19,
    7,
    24,
    3,
    83],⟨areaIndex (6,7,9),true,(133751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[178,
    15,
    166,
    8,
    208,
    38,
    33],⟨areaIndex (0,4,6),true,(33747/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[179,
    16,
    167,
    9,
    208,
    38,
    112],⟨areaIndex (0,5,6),true,(149301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[177,
    5,
    168,
    179,
    42,
    37,
    186],⟨areaIndex (0,6,9),true,(31981/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,9),true,(31981/250000)⟩,
    ⟨areaIndex (0,5,6),true,(149301/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(33747/200000)⟩,
    ⟨areaIndex (6,7,9),true,(133751/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(66173/500000)⟩,
    ⟨areaIndex (6,7,8),true,(10491/62500)⟩,
    ⟨areaIndex (3,6,8),true,(79939/500000)⟩,
    ⟨areaIndex (2,7,9),true,(94003/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[75,
    132,
    167,
    17,
    20,
    61,
    143],⟨areaIndex (3,7,9),true,(97503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[151,
    133,
    142,
    150,
    213,
    212,
    27],⟨areaIndex (0,1,9),true,(19091/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[152,
    134,
    143,
    151,
    167,
    162,
    20],⟨areaIndex (2,6,9),true,(49849/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[137,
    131,
    135,
    16,
    24,
    15,
    22],⟨areaIndex (2,7,9),true,(94477/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[6,
    207,
    164],⟨areaIndex (0,2,4),true,(70947/200000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    208,
    161],⟨areaIndex (0,2,5),true,(335301/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[8,
    206,
    21],⟨areaIndex (0,3,4),true,(412689/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[207,
    7,
    16],⟨areaIndex (0,3,9),true,(8839/25000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,9),true,(8839/25000)⟩,
    ⟨areaIndex (0,3,4),true,(412689/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(335301/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(70947/200000)⟩,
    ⟨areaIndex (2,7,9),true,(94477/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(49849/500000)⟩,
    ⟨areaIndex (0,1,9),true,(19091/200000)⟩,
    ⟨areaIndex (3,7,9),true,(97503/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 27,[10,
    198,
    12],⟨areaIndex (0,4,7),true,(394081/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[196,
    31,
    141],⟨areaIndex (0,4,8),true,(327487/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[21,
    18,
    7],⟨areaIndex (1,2,9),true,(82403/250000)⟩⟩,
    .regular ⟨.polynomial 31,[35,
    191,
    26],⟨areaIndex (1,3,4),true,(374039/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[192,
    181,
    18],⟨areaIndex (1,3,8),true,(172939/500000)⟩⟩,
    .regular ⟨.polynomial 42,[37,
    23,
    17],⟨areaIndex (1,4,7),true,(401543/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[181,
    31,
    146],⟨areaIndex (1,4,8),true,(63673/200000)⟩⟩,
    .regular ⟨.polynomial 35,[25,
    184,
    20],⟨areaIndex (1,7,8),true,(12499/31250)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,7,8),true,(12499/31250)⟩,
    ⟨areaIndex (1,4,8),true,(63673/200000)⟩,
    ⟨areaIndex (1,4,7),true,(401543/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(172939/500000)⟩,
    ⟨areaIndex (1,3,4),true,(374039/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(82403/250000)⟩,
    ⟨areaIndex (0,4,8),true,(327487/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(394081/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 36,[26,
    24,
    19],⟨areaIndex (1,7,9),true,(74103/200000)⟩⟩,
    .regular ⟨.polynomial 37,[149,
    30,
    145],⟨areaIndex (4,6,8),true,(11411/40000)⟩⟩,
    .regular ⟨.polynomial 43,[229,
    43,
    227,
    8,
    212],⟨areaIndex (0,1,8),true,(107447/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[228,
    1,
    21,
    188,
    195],⟨areaIndex (0,6,8),true,(117767/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[229,
    2,
    22,
    189,
    209],⟨areaIndex (1,4,6),true,(131389/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[230,
    133,
    22,
    190,
    210],⟨areaIndex (1,5,6),true,(10949/100000)⟩⟩,
    .regular ⟨.polynomial 39,[15,
    154,
    12,
    171,
    172],⟨areaIndex (0,4,9),true,(2238/15625)⟩⟩,
    .regular ⟨.polynomial 44,[205,
    84,
    9,
    187,
    202],⟨areaIndex (2,4,7),true,(1541/15625)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,7),true,(1541/15625)⟩,
    ⟨areaIndex (0,4,9),true,(2238/15625)⟩,
    ⟨areaIndex (1,5,6),true,(10949/100000)⟩,
    ⟨areaIndex (1,4,6),true,(131389/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(117767/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(107447/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(11411/40000)⟩,
    ⟨areaIndex (1,7,9),true,(74103/200000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 9,[206,
    167,
    8,
    188,
    177],⟨areaIndex (1,3,7),true,(62467/500000)⟩⟩,
    .regular ⟨.polynomial 9,[207,
    168,
    9,
    189,
    204],⟨areaIndex (2,7,8),true,(96487/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[37,
    8,
    195,
    186,
    202],⟨areaIndex (2,6,8),true,(64681/500000)⟩⟩,
    .regular ⟨.polynomial 41,[15,
    159,
    12,
    176,
    177],⟨areaIndex (1,4,9),true,(33497/250000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    205] ⟨areaIndex (1,2,3),true,(23743/200000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    179] ⟨areaIndex (3,4,6),true,(18907/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[234,
    186,
    31,
    233,
    21,
    6,
    169],⟨areaIndex (4,6,7),true,(133139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[235,
    187,
    32,
    234,
    8,
    188,
    168],⟨areaIndex (4,6,9),true,(99501/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,9),true,(99501/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(133139/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(18907/125000)⟩,
    ⟨areaIndex (1,2,3),true,(23743/200000)⟩,
    ⟨areaIndex (1,4,9),true,(33497/250000)⟩,
    ⟨areaIndex (2,6,8),true,(64681/500000)⟩,
    ⟨areaIndex (2,7,8),true,(96487/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(62467/500000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[233,
    2,
    34,
    232,
    234,
    196,
    8],⟨areaIndex (2,6,7),true,(46811/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[230,
    42,
    33,
    233,
    246,
    4,
    22],⟨areaIndex (1,2,6),true,(26603/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[231,
    43,
    34,
    234,
    242,
    9,
    17],⟨areaIndex (1,6,7),true,(35073/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[228,
    4,
    225,
    37,
    27,
    184,
    34],⟨areaIndex (3,6,9),true,(133713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[227,
    168,
    223,
    13,
    245,
    15,
    205],⟨areaIndex (1,6,9),true,(12227/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[222,
    197,
    16,
    3,
    24,
    200,
    188],⟨areaIndex (3,6,8),true,(160177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[223,
    198,
    17,
    4,
    22,
    12,
    171],⟨areaIndex (6,7,8),true,(169569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[223,
    195,
    17,
    5,
    25,
    15,
    178],⟨areaIndex (4,6,7),true,(133801/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,6,7),true,(133801/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(169569/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160177/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(12227/125000)⟩,
    ⟨areaIndex (3,6,9),true,(133713/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(35073/250000)⟩,
    ⟨areaIndex (1,2,6),true,(26603/200000)⟩,
    ⟨areaIndex (2,6,7),true,(46811/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[224,
    196,
    18,
    6,
    23,
    36,
    127],⟨areaIndex (6,7,9),true,(134813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[222,
    14,
    210,
    7,
    252,
    36,
    31],⟨areaIndex (0,4,6),true,(85151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[223,
    15,
    211,
    8,
    252,
    36,
    156],⟨areaIndex (0,5,6),true,(149557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[221,
    5,
    212,
    223,
    41,
    35,
    230],⟨areaIndex (0,6,9),true,(128507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[119,
    176,
    211,
    16,
    19,
    105,
    187],⟨areaIndex (3,7,9),true,(24417/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[195,
    177,
    186,
    194,
    257,
    256,
    26],⟨areaIndex (0,1,9),true,(19159/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[196,
    178,
    187,
    195,
    211,
    206,
    19],⟨areaIndex (2,6,9),true,(25009/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[181,
    175,
    179,
    15,
    23,
    14,
    21],⟨areaIndex (2,7,9),true,(94969/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,7,9),true,(94969/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(25009/250000)⟩,
    ⟨areaIndex (0,1,9),true,(19159/200000)⟩,
    ⟨areaIndex (3,7,9),true,(24417/250000)⟩,
    ⟨areaIndex (0,6,9),true,(128507/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(149557/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(85151/500000)⟩,
    ⟨areaIndex (6,7,9),true,(134813/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 23,[6,
    251,
    208],⟨areaIndex (0,2,4),true,(178151/500000)⟩⟩,
    .regular ⟨.polynomial 24,[6,
    252,
    205],⟨areaIndex (0,2,5),true,(335557/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[8,
    250,
    20],⟨areaIndex (0,3,4),true,(207279/500000)⟩⟩,
    .regular ⟨.polynomial 26,[251,
    7,
    15],⟨areaIndex (0,3,9),true,(17761/50000)⟩⟩,
    .regular ⟨.polynomial 28,[239,
    29,
    184],⟨areaIndex (0,4,8),true,(20577/62500)⟩⟩,
    .regular ⟨.polynomial 45,[243,
    33,
    14],⟨areaIndex (0,7,8),true,(23771/62500)⟩⟩,
    .regular ⟨.polynomial 30,[20,
    17,
    7],⟨areaIndex (1,2,9),true,(330867/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[34,
    235,
    25],⟨areaIndex (1,3,4),true,(75129/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,3,4),true,(75129/200000)⟩,
    ⟨areaIndex (1,2,9),true,(330867/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(23771/62500)⟩,
    ⟨areaIndex (0,4,8),true,(20577/62500)⟩,
    ⟨areaIndex (0,3,9),true,(17761/50000)⟩,
    ⟨areaIndex (0,3,4),true,(207279/500000)⟩,
    ⟨areaIndex (0,2,5),true,(335557/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(178151/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 32,[236,
    225,
    18],⟨areaIndex (1,3,8),true,(346177/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[36,
    22,
    17],⟨areaIndex (1,4,7),true,(202741/500000)⟩⟩,
    .regular ⟨.polynomial 34,[225,
    30,
    190],⟨areaIndex (1,4,8),true,(79997/250000)⟩⟩,
    .regular ⟨.polynomial 35,[24,
    228,
    20],⟨areaIndex (1,7,8),true,(402861/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    23,
    19],⟨areaIndex (1,7,9),true,(372921/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[193,
    29,
    189],⟨areaIndex (4,6,8),true,(285501/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[273,
    42,
    271,
    9,
    256],⟨areaIndex (0,1,8),true,(108153/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[272,
    1,
    21,
    232,
    239],⟨areaIndex (0,6,8),true,(14779/125000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,6,8),true,(14779/125000)⟩,
    ⟨areaIndex (0,1,8),true,(108153/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(285501/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(372921/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(402861/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(79997/250000)⟩,
    ⟨areaIndex (1,4,7),true,(202741/500000)⟩,
    ⟨areaIndex (1,3,8),true,(346177/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 7,[273,
    2,
    22,
    233,
    253],⟨areaIndex (1,4,6),true,(32977/250000)⟩⟩,
    .regular ⟨.polynomial 38,[274,
    177,
    22,
    234,
    254],⟨areaIndex (1,5,6),true,(27391/250000)⟩⟩,
    .regular ⟨.polynomial 46,[268,
    209,
    12,
    230,
    219],⟨areaIndex (0,3,7),true,(119959/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[16,
    210,
    0,
    218,
    266],⟨areaIndex (3,4,7),true,(102543/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    200,
    15,
    217,
    218],⟨areaIndex (0,4,9),true,(143931/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[251,
    1,
    11,
    233,
    248],⟨areaIndex (2,4,7),true,(49717/500000)⟩⟩,
    .regular ⟨.polynomial 9,[252,
    213,
    10,
    234,
    223],⟨areaIndex (1,3,7),true,(125667/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[253,
    214,
    11,
    235,
    250],⟨areaIndex (2,7,8),true,(97053/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,7,8),true,(97053/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(125667/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(49717/500000)⟩,
    ⟨areaIndex (0,4,9),true,(143931/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(102543/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(119959/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(27391/250000)⟩,
    ⟨areaIndex (1,4,6),true,(32977/250000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 10,[38,
    10,
    241,
    232,
    248],⟨areaIndex (2,6,8),true,(26009/200000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    205,
    14,
    222,
    223],⟨areaIndex (1,4,9),true,(33653/250000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    251] ⟨areaIndex (1,2,3),true,(119167/1000000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    225] ⟨areaIndex (3,4,6),true,(9461/62500)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[280,
    232,
    33,
    279,
    7,
    233,
    213],⟨areaIndex (4,6,9),true,(12449/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[278,
    1,
    35,
    277,
    279,
    241,
    7],⟨areaIndex (2,6,7),true,(5857/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[275,
    42,
    34,
    278,
    291,
    3,
    23],⟨areaIndex (1,2,6),true,(26663/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[276,
    43,
    35,
    279,
    287,
    8,
    18],⟨areaIndex (1,6,7),true,(17603/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,6,7),true,(17603/125000)⟩,
    ⟨areaIndex (1,2,6),true,(26663/200000)⟩,
    ⟨areaIndex (2,6,7),true,(5857/62500)⟩,
    ⟨areaIndex (4,6,9),true,(12449/125000)⟩,
    ⟨areaIndex (3,4,6),true,(9461/62500)⟩,
    ⟨areaIndex (1,2,3),true,(119167/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(33653/250000)⟩,
    ⟨areaIndex (2,6,8),true,(26009/200000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[273,
    40,
    270,
    38,
    28,
    229,
    35],⟨areaIndex (3,6,9),true,(134207/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[272,
    213,
    268,
    12,
    290,
    16,
    250],⟨areaIndex (1,6,9),true,(97881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,3,8,false⟩,[267,
    242,
    17,
    3,
    25,
    245,
    233],⟨areaIndex (3,6,8),true,(160293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[268,
    243,
    18,
    4,
    23,
    11,
    216],⟨areaIndex (6,7,8),true,(21301/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[268,
    240,
    18,
    5,
    26,
    14,
    223],⟨areaIndex (4,6,7),true,(26887/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[269,
    241,
    19,
    6,
    24,
    37,
    172],⟨areaIndex (6,7,9),true,(8467/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[267,
    13,
    255,
    7,
    297,
    37,
    33],⟨areaIndex (0,4,6),true,(85463/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[268,
    14,
    256,
    8,
    297,
    37,
    201],⟨areaIndex (0,5,6),true,(149647/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,6),true,(149647/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(85463/500000)⟩,
    ⟨areaIndex (6,7,9),true,(8467/62500)⟩,
    ⟨areaIndex (4,6,7),true,(26887/200000)⟩,
    ⟨areaIndex (6,7,8),true,(21301/125000)⟩,
    ⟨areaIndex (3,6,8),true,(160293/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(97881/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(134207/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[266,
    5,
    257,
    268,
    42,
    36,
    275],⟨areaIndex (0,6,9),true,(128809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[263,
    4,
    9,
    24,
    32,
    240,
    232],⟨areaIndex (3,6,8),true,(160431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[165,
    222,
    257,
    16,
    19,
    22,
    233],⟨areaIndex (3,7,9),true,(48887/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[241,
    223,
    232,
    240,
    303,
    302,
    28],⟨areaIndex (0,1,9),true,(23983/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[242,
    224,
    233,
    241,
    257,
    252,
    19],⟨areaIndex (2,6,9),true,(12521/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[227,
    221,
    225,
    16,
    23,
    15,
    21],⟨areaIndex (2,7,9),true,(19053/200000)⟩⟩,
    .regular ⟨.polynomial 23,[7,
    297,
    254],⟨areaIndex (0,2,4),true,(178463/500000)⟩⟩,
    .regular ⟨.polynomial 24,[7,
    298,
    251],⟨areaIndex (0,2,5),true,(335647/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,2,5),true,(335647/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(178463/500000)⟩,
    ⟨areaIndex (2,7,9),true,(19053/200000)⟩,
    ⟨areaIndex (2,6,9),true,(12521/125000)⟩,
    ⟨areaIndex (0,1,9),true,(23983/250000)⟩,
    ⟨areaIndex (3,7,9),true,(48887/500000)⟩,
    ⟨areaIndex (3,6,8),true,(160431/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(128809/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 25,[9,
    296,
    20],⟨areaIndex (0,3,4),true,(207651/500000)⟩⟩,
    .regular ⟨.polynomial 26,[297,
    8,
    16],⟨areaIndex (0,3,9),true,(22251/62500)⟩⟩,
    .regular ⟨.polynomial 28,[285,
    29,
    230],⟨areaIndex (0,4,8),true,(329931/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[289,
    35,
    15],⟨areaIndex (0,7,8),true,(9541/25000)⟩⟩,
    .regular ⟨.polynomial 30,[21,
    18,
    7],⟨areaIndex (1,2,9),true,(82841/250000)⟩⟩,
    .regular ⟨.polynomial 31,[36,
    281,
    25],⟨areaIndex (1,3,4),true,(94071/250000)⟩⟩,
    .regular ⟨.polynomial 32,[282,
    271,
    12],⟨areaIndex (1,3,8),true,(346431/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[38,
    23,
    18],⟨areaIndex (1,4,7),true,(407167/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,4,7),true,(407167/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(346431/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(94071/250000)⟩,
    ⟨areaIndex (1,2,9),true,(82841/250000)⟩,
    ⟨areaIndex (0,7,8),true,(9541/25000)⟩,
    ⟨areaIndex (0,4,8),true,(329931/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(22251/62500)⟩,
    ⟨areaIndex (0,3,4),true,(207651/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 34,[271,
    30,
    236],⟨areaIndex (1,4,8),true,(80153/250000)⟩⟩,
    .regular ⟨.polynomial 35,[25,
    274,
    21],⟨areaIndex (1,7,8),true,(50529/125000)⟩⟩,
    .regular ⟨.polynomial 36,[26,
    24,
    20],⟨areaIndex (1,7,9),true,(374177/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[239,
    30,
    235],⟨areaIndex (4,6,8),true,(35699/125000)⟩⟩,
    .regular ⟨.polynomial 43,[319,
    44,
    317,
    9,
    302],⟨areaIndex (0,1,8),true,(54217/500000)⟩⟩,
    .regular ⟨.polynomial 7,[318,
    1,
    22,
    278,
    285],⟨areaIndex (0,6,8),true,(118417/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[319,
    2,
    23,
    279,
    299],⟨areaIndex (1,4,6),true,(26423/200000)⟩⟩,
    .regular ⟨.polynomial 38,[320,
    223,
    23,
    280,
    300],⟨areaIndex (1,5,6),true,(10959/100000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,5,6),true,(10959/100000)⟩,
    ⟨areaIndex (1,4,6),true,(26423/200000)⟩,
    ⟨areaIndex (0,6,8),true,(118417/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(54217/500000)⟩,
    ⟨areaIndex (4,6,8),true,(35699/125000)⟩,
    ⟨areaIndex (1,7,9),true,(374177/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(50529/125000)⟩,
    ⟨areaIndex (1,4,8),true,(80153/250000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 46,[314,
    255,
    12,
    276,
    265],⟨areaIndex (0,3,7),true,(120289/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[16,
    256,
    0,
    264,
    312],⟨areaIndex (3,4,7),true,(102773/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    246,
    15,
    263,
    264],⟨areaIndex (0,4,9),true,(144211/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[297,
    1,
    11,
    279,
    294],⟨areaIndex (2,4,7),true,(99809/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[298,
    259,
    10,
    280,
    269],⟨areaIndex (1,3,7),true,(25203/200000)⟩⟩,
    .regular ⟨.polynomial 9,[299,
    260,
    11,
    281,
    296],⟨areaIndex (2,7,8),true,(48661/500000)⟩⟩,
    .regular ⟨.polynomial 10,[39,
    10,
    287,
    278,
    294],⟨areaIndex (2,6,8),true,(130317/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    251,
    14,
    268,
    269],⟨areaIndex (1,4,9),true,(134857/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,4,9),true,(134857/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(130317/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(48661/500000)⟩,
    ⟨areaIndex (1,3,7),true,(25203/200000)⟩,
    ⟨areaIndex (2,4,7),true,(99809/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(144211/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(102773/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(120289/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    297] ⟨areaIndex (1,2,3),true,(59673/500000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    271] ⟨areaIndex (3,4,6),true,(2366/15625)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[326,
    278,
    34,
    325,
    7,
    279,
    259],⟨areaIndex (4,6,9),true,(24907/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[324,
    1,
    36,
    323,
    325,
    287,
    7],⟨areaIndex (2,6,7),true,(93753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[321,
    43,
    35,
    324,
    337,
    3,
    23],⟨areaIndex (1,2,6),true,(66719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[322,
    44,
    36,
    325,
    333,
    8,
    18],⟨areaIndex (1,6,7),true,(28219/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[319,
    41,
    316,
    39,
    28,
    275,
    35],⟨areaIndex (3,6,9),true,(26909/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[318,
    259,
    314,
    12,
    336,
    16,
    296],⟨areaIndex (1,6,9),true,(97907/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,6,9),true,(97907/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(26909/200000)⟩,
    ⟨areaIndex (1,6,7),true,(28219/200000)⟩,
    ⟨areaIndex (1,2,6),true,(66719/500000)⟩,
    ⟨areaIndex (2,6,7),true,(93753/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(24907/250000)⟩,
    ⟨areaIndex (3,4,6),true,(2366/15625)⟩,
    ⟨areaIndex (1,2,3),true,(59673/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[313,
    288,
    17,
    3,
    22,
    10,
    261],⟨areaIndex (6,7,8),true,(170801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[313,
    285,
    17,
    4,
    25,
    13,
    268],⟨areaIndex (4,6,7),true,(13471/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[314,
    286,
    18,
    5,
    23,
    36,
    217],⟨areaIndex (6,7,9),true,(135841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[312,
    12,
    300,
    6,
    342,
    36,
    32],⟨areaIndex (0,4,6),true,(171177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[313,
    13,
    301,
    7,
    342,
    36,
    246],⟨areaIndex (0,5,6),true,(149681/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[311,
    43,
    302,
    313,
    41,
    35,
    320],⟨areaIndex (0,6,9),true,(32237/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[308,
    4,
    8,
    23,
    31,
    285,
    277],⟨areaIndex (3,6,8),true,(160603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[210,
    267,
    302,
    15,
    18,
    21,
    278],⟨areaIndex (3,7,9),true,(97839/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,7,9),true,(97839/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160603/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(32237/250000)⟩,
    ⟨areaIndex (0,5,6),true,(149681/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(171177/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(135841/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(13471/100000)⟩,
    ⟨areaIndex (6,7,8),true,(170801/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[286,
    268,
    277,
    285,
    348,
    347,
    27],⟨areaIndex (0,1,9),true,(47993/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[287,
    269,
    278,
    286,
    302,
    297,
    18],⟨areaIndex (2,6,9),true,(100221/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[272,
    266,
    270,
    15,
    22,
    14,
    20],⟨areaIndex (2,7,9),true,(95403/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[7,
    342,
    299],⟨areaIndex (0,2,4),true,(357177/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[7,
    343,
    296],⟨areaIndex (0,2,5),true,(335681/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[9,
    341,
    19],⟨areaIndex (0,3,4),true,(415601/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[342,
    8,
    15],⟨areaIndex (0,3,9),true,(356493/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[330,
    28,
    275],⟨areaIndex (0,4,8),true,(330211/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,8),true,(330211/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(356493/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(415601/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(335681/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(357177/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(95403/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(100221/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(47993/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 45,[334,
    34,
    15],⟨areaIndex (0,7,8),true,(191109/500000)⟩⟩,
    .regular ⟨.polynomial 30,[20,
    17,
    7],⟨areaIndex (1,2,9),true,(165783/500000)⟩⟩,
    .regular ⟨.polynomial 31,[35,
    326,
    24],⟨areaIndex (1,3,4),true,(376539/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[327,
    316,
    12],⟨areaIndex (1,3,8),true,(346603/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[37,
    22,
    18],⟨areaIndex (1,4,7),true,(5099/12500)⟩⟩,
    .regular ⟨.polynomial 34,[316,
    29,
    281],⟨areaIndex (1,4,8),true,(320857/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[24,
    319,
    21],⟨areaIndex (1,7,8),true,(12653/31250)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    23,
    20],⟨areaIndex (1,7,9),true,(374843/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,7,9),true,(374843/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(12653/31250)⟩,
    ⟨areaIndex (1,4,8),true,(320857/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(5099/12500)⟩,
    ⟨areaIndex (1,3,8),true,(346603/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(376539/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(165783/500000)⟩,
    ⟨areaIndex (0,7,8),true,(191109/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 37,[284,
    29,
    280],⟨areaIndex (4,6,8),true,(71407/250000)⟩⟩,
    .regular ⟨.polynomial 43,[364,
    43,
    362,
    9,
    347],⟨areaIndex (0,1,8),true,(108547/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[363,
    1,
    22,
    323,
    330],⟨areaIndex (0,6,8),true,(29623/250000)⟩⟩,
    .regular ⟨.polynomial 7,[364,
    2,
    23,
    324,
    344],⟨areaIndex (1,4,6),true,(66099/500000)⟩⟩,
    .regular ⟨.polynomial 38,[365,
    268,
    23,
    325,
    345],⟨areaIndex (1,5,6),true,(137/1250)⟩⟩,
    .regular ⟨.polynomial 46,[359,
    300,
    12,
    321,
    310],⟨areaIndex (0,3,7),true,(30109/250000)⟩⟩,
    .regular ⟨.polynomial 47,[16,
    301,
    0,
    309,
    357],⟨areaIndex (3,4,7),true,(102871/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    291,
    15,
    308,
    309],⟨areaIndex (0,4,9),true,(144323/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,9),true,(144323/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(102871/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(30109/250000)⟩,
    ⟨areaIndex (1,5,6),true,(137/1250)⟩,
    ⟨areaIndex (1,4,6),true,(66099/500000)⟩,
    ⟨areaIndex (0,6,8),true,(29623/250000)⟩,
    ⟨areaIndex (0,1,8),true,(108547/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(71407/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 44,[342,
    1,
    11,
    324,
    339],⟨areaIndex (2,4,7),true,(12497/125000)⟩⟩,
    .regular ⟨.polynomial 9,[343,
    304,
    10,
    325,
    314],⟨areaIndex (1,3,7),true,(126183/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[344,
    305,
    11,
    326,
    341],⟨areaIndex (2,7,8),true,(24363/250000)⟩⟩,
    .regular ⟨.polynomial 10,[38,
    10,
    332,
    323,
    339],⟨areaIndex (2,6,8),true,(130429/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    296,
    14,
    313,
    314],⟨areaIndex (1,4,9),true,(67477/500000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    342] ⟨areaIndex (1,2,3),true,(59709/500000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    316] ⟨areaIndex (3,4,6),true,(151443/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[371,
    323,
    34,
    370,
    7,
    324,
    304],⟨areaIndex (4,6,9),true,(99643/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,6,9),true,(99643/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(151443/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(59709/500000)⟩,
    ⟨areaIndex (1,4,9),true,(67477/500000)⟩,
    ⟨areaIndex (2,6,8),true,(130429/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(24363/250000)⟩,
    ⟨areaIndex (1,3,7),true,(126183/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(12497/125000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[369,
    1,
    36,
    368,
    370,
    332,
    7],⟨areaIndex (2,6,7),true,(23443/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[366,
    42,
    35,
    369,
    382,
    3,
    23],⟨areaIndex (1,2,6),true,(8343/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[367,
    43,
    36,
    370,
    378,
    8,
    18],⟨areaIndex (1,6,7),true,(28247/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[364,
    41,
    361,
    39,
    28,
    320,
    35],⟨areaIndex (3,6,9),true,(33679/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[363,
    304,
    359,
    12,
    381,
    16,
    341],⟨areaIndex (1,6,9),true,(97917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[358,
    333,
    17,
    3,
    22,
    10,
    306],⟨areaIndex (6,7,8),true,(42747/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[358,
    330,
    17,
    4,
    25,
    13,
    313],⟨areaIndex (4,6,7),true,(134833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[359,
    331,
    18,
    5,
    23,
    36,
    262],⟨areaIndex (6,7,9),true,(17003/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (6,7,9),true,(17003/125000)⟩,
    ⟨areaIndex (4,6,7),true,(134833/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(42747/250000)⟩,
    ⟨areaIndex (1,6,9),true,(97917/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33679/250000)⟩,
    ⟨areaIndex (1,6,7),true,(28247/200000)⟩,
    ⟨areaIndex (1,2,6),true,(8343/62500)⟩,
    ⟨areaIndex (2,6,7),true,(23443/250000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[357,
    12,
    345,
    6,
    387,
    36,
    32],⟨areaIndex (0,4,6),true,(85639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[358,
    13,
    346,
    7,
    387,
    36,
    291],⟨areaIndex (0,5,6),true,(29939/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[356,
    43,
    347,
    358,
    41,
    35,
    365],⟨areaIndex (0,6,9),true,(5161/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[353,
    4,
    8,
    23,
    31,
    330,
    322],⟨areaIndex (3,6,8),true,(160693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[255,
    312,
    347,
    15,
    18,
    21,
    323],⟨areaIndex (3,7,9),true,(97869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[331,
    313,
    322,
    330,
    393,
    392,
    27],⟨areaIndex (0,1,9),true,(12001/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[332,
    314,
    323,
    331,
    347,
    342,
    18],⟨areaIndex (2,6,9),true,(50121/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[317,
    311,
    315,
    15,
    22,
    14,
    20],⟨areaIndex (2,7,9),true,(95467/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,9),true,(95467/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(50121/500000)⟩,
    ⟨areaIndex (0,1,9),true,(12001/125000)⟩,
    ⟨areaIndex (3,7,9),true,(97869/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160693/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(5161/40000)⟩,
    ⟨areaIndex (0,5,6),true,(29939/200000)⟩,
    ⟨areaIndex (0,4,6),true,(85639/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 23,[7,
    387,
    344],⟨areaIndex (0,2,4),true,(178639/500000)⟩⟩,
    .regular ⟨.polynomial 24,[7,
    388,
    341],⟨areaIndex (0,2,5),true,(67139/200000)⟩⟩,
    .regular ⟨.polynomial 25,[9,
    386,
    19],⟨areaIndex (0,3,4),true,(415721/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[387,
    8,
    15],⟨areaIndex (0,3,9),true,(356741/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[375,
    28,
    320],⟨areaIndex (0,4,8),true,(330323/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[379,
    34,
    15],⟨areaIndex (0,7,8),true,(4781/12500)⟩⟩,
    .regular ⟨.polynomial 30,[20,
    17,
    7],⟨areaIndex (1,2,9),true,(331647/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[35,
    371,
    24],⟨areaIndex (1,3,4),true,(376641/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,3,4),true,(376641/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(331647/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(4781/12500)⟩,
    ⟨areaIndex (0,4,8),true,(330323/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(356741/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(415721/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(67139/200000)⟩,
    ⟨areaIndex (0,2,4),true,(178639/500000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 32,[372,
    361,
    12],⟨areaIndex (1,3,8),true,(346693/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[37,
    22,
    18],⟨areaIndex (1,4,7),true,(204133/500000)⟩⟩,
    .regular ⟨.polynomial 34,[361,
    29,
    326],⟨areaIndex (1,4,8),true,(160477/500000)⟩⟩,
    .regular ⟨.polynomial 35,[24,
    364,
    21],⟨areaIndex (1,7,8),true,(405223/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    23,
    20],⟨areaIndex (1,7,9),true,(46897/125000)⟩⟩,
    .regular ⟨.polynomial 37,[329,
    29,
    325],⟨areaIndex (4,6,8),true,(285643/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[409,
    43,
    407,
    9,
    392],⟨areaIndex (0,1,8),true,(6787/62500)⟩⟩,
    .regular ⟨.polynomial 7,[408,
    1,
    22,
    368,
    375],⟨areaIndex (0,6,8),true,(59261/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,6,8),true,(59261/500000)⟩,
    ⟨areaIndex (0,1,8),true,(6787/62500)⟩,
    ⟨areaIndex (4,6,8),true,(285643/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(46897/125000)⟩,
    ⟨areaIndex (1,7,8),true,(405223/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(160477/500000)⟩,
    ⟨areaIndex (1,4,7),true,(204133/500000)⟩,
    ⟨areaIndex (1,3,8),true,(346693/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 7,[409,
    2,
    23,
    369,
    389],⟨areaIndex (1,4,6),true,(16529/125000)⟩⟩,
    .regular ⟨.polynomial 38,[410,
    313,
    23,
    370,
    390],⟨areaIndex (1,5,6),true,(27401/250000)⟩⟩,
    .regular ⟨.polynomial 46,[404,
    345,
    12,
    366,
    355],⟨areaIndex (0,3,7),true,(60251/500000)⟩⟩,
    .regular ⟨.polynomial 47,[16,
    346,
    0,
    354,
    402],⟨areaIndex (3,4,7),true,(102913/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    336,
    15,
    353,
    354],⟨areaIndex (0,4,9),true,(9023/62500)⟩⟩,
    .regular ⟨.polynomial 44,[387,
    1,
    11,
    369,
    384],⟨areaIndex (2,4,7),true,(25013/250000)⟩⟩,
    .regular ⟨.polynomial 9,[388,
    349,
    10,
    370,
    359],⟨areaIndex (1,3,7),true,(63133/500000)⟩⟩,
    .regular ⟨.polynomial 9,[389,
    350,
    11,
    371,
    386],⟨areaIndex (2,7,8),true,(24379/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,7,8),true,(24379/250000)⟩,
    ⟨areaIndex (1,3,7),true,(63133/500000)⟩,
    ⟨areaIndex (2,4,7),true,(25013/250000)⟩,
    ⟨areaIndex (0,4,9),true,(9023/62500)⟩,
    ⟨areaIndex (3,4,7),true,(102913/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(60251/500000)⟩,
    ⟨areaIndex (1,5,6),true,(27401/250000)⟩,
    ⟨areaIndex (1,4,6),true,(16529/125000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 10,[38,
    10,
    377,
    368,
    384],⟨areaIndex (2,6,8),true,(65237/500000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    341,
    14,
    358,
    359],⟨areaIndex (1,4,9),true,(8437/62500)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    387] ⟨areaIndex (1,2,3),true,(14931/125000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    361] ⟨areaIndex (3,4,6),true,(151451/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[416,
    368,
    34,
    415,
    7,
    369,
    349],⟨areaIndex (4,6,9),true,(1557/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[414,
    1,
    36,
    413,
    415,
    377,
    7],⟨areaIndex (2,6,7),true,(4689/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[411,
    42,
    35,
    414,
    427,
    3,
    23],⟨areaIndex (1,2,6),true,(133509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[412,
    43,
    36,
    415,
    423,
    8,
    18],⟨areaIndex (1,6,7),true,(28261/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,6,7),true,(28261/200000)⟩,
    ⟨areaIndex (1,2,6),true,(133509/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(4689/50000)⟩,
    ⟨areaIndex (4,6,9),true,(1557/15625)⟩,
    ⟨areaIndex (3,4,6),true,(151451/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(14931/125000)⟩,
    ⟨areaIndex (1,4,9),true,(8437/62500)⟩,
    ⟨areaIndex (2,6,8),true,(65237/500000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[409,
    41,
    406,
    39,
    28,
    365,
    35],⟨areaIndex (3,6,9),true,(67399/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[408,
    349,
    404,
    12,
    426,
    16,
    386],⟨areaIndex (1,6,9),true,(48961/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[403,
    378,
    17,
    3,
    22,
    10,
    351],⟨areaIndex (6,7,8),true,(4277/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[403,
    375,
    17,
    4,
    25,
    13,
    358],⟨areaIndex (4,6,7),true,(13489/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[404,
    376,
    18,
    5,
    23,
    36,
    307],⟨areaIndex (6,7,9),true,(136111/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[402,
    12,
    390,
    6,
    432,
    36,
    32],⟨areaIndex (0,4,6),true,(171319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[403,
    13,
    391,
    7,
    432,
    36,
    336],⟨areaIndex (0,5,6),true,(149701/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[401,
    43,
    392,
    403,
    41,
    35,
    410],⟨areaIndex (0,6,9),true,(129063/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,6,9),true,(129063/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(149701/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(171319/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(136111/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(13489/100000)⟩,
    ⟨areaIndex (6,7,8),true,(4277/25000)⟩,
    ⟨areaIndex (1,6,9),true,(48961/500000)⟩,
    ⟨areaIndex (3,6,9),true,(67399/500000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[398,
    4,
    8,
    23,
    31,
    375,
    367],⟨areaIndex (3,6,8),true,(80369/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[300,
    357,
    392,
    15,
    18,
    21,
    368],⟨areaIndex (3,7,9),true,(97883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[376,
    358,
    367,
    375,
    438,
    437,
    27],⟨areaIndex (0,1,9),true,(96017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[377,
    359,
    368,
    376,
    392,
    387,
    18],⟨areaIndex (2,6,9),true,(100251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[362,
    356,
    360,
    15,
    22,
    14,
    20],⟨areaIndex (2,7,9),true,(11937/125000)⟩⟩,
    .regular ⟨.polynomial 23,[7,
    432,
    389],⟨areaIndex (0,2,4),true,(357319/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[7,
    433,
    386],⟨areaIndex (0,2,5),true,(335701/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[9,
    431,
    19],⟨areaIndex (0,3,4),true,(41577/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,4),true,(41577/100000)⟩,
    ⟨areaIndex (0,2,5),true,(335701/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(357319/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(11937/125000)⟩,
    ⟨areaIndex (2,6,9),true,(100251/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(96017/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(97883/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(80369/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 26,[432,
    8,
    15],⟨areaIndex (0,3,9),true,(356861/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[420,
    28,
    365],⟨areaIndex (0,4,8),true,(5162/15625)⟩⟩,
    .regular ⟨.polynomial 45,[424,
    34,
    15],⟨areaIndex (0,7,8),true,(191301/500000)⟩⟩,
    .regular ⟨.polynomial 30,[20,
    17,
    7],⟨areaIndex (1,2,9),true,(165841/500000)⟩⟩,
    .regular ⟨.polynomial 31,[35,
    416,
    24],⟨areaIndex (1,3,4),true,(376683/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[417,
    406,
    12],⟨areaIndex (1,3,8),true,(173369/500000)⟩⟩,
    .regular ⟨.polynomial 42,[37,
    22,
    18],⟨areaIndex (1,4,7),true,(408427/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[406,
    29,
    371],⟨areaIndex (1,4,8),true,(10031/31250)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,4,8),true,(10031/31250)⟩,
    ⟨areaIndex (1,4,7),true,(408427/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(173369/500000)⟩,
    ⟨areaIndex (1,3,4),true,(376683/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(165841/500000)⟩,
    ⟨areaIndex (0,7,8),true,(191301/500000)⟩,
    ⟨areaIndex (0,4,8),true,(5162/15625)⟩,
    ⟨areaIndex (0,3,9),true,(356861/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 35,[24,
    409,
    21],⟨areaIndex (1,7,8),true,(81077/200000)⟩⟩,
    .regular ⟨.polynomial 36,[25,
    23,
    20],⟨areaIndex (1,7,9),true,(187669/500000)⟩⟩,
    .regular ⟨.polynomial 37,[374,
    29,
    370],⟨areaIndex (4,6,8),true,(17853/62500)⟩⟩,
    .regular ⟨.polynomial 43,[454,
    43,
    452,
    9,
    437],⟨areaIndex (0,1,8),true,(10861/100000)⟩⟩,
    .regular ⟨.polynomial 7,[453,
    1,
    22,
    413,
    420],⟨areaIndex (0,6,8),true,(59267/500000)⟩⟩,
    .regular ⟨.polynomial 7,[454,
    2,
    23,
    414,
    434],⟨areaIndex (1,4,6),true,(26449/200000)⟩⟩,
    .regular ⟨.polynomial 38,[455,
    358,
    23,
    415,
    435],⟨areaIndex (1,5,6),true,(54803/500000)⟩⟩,
    .regular ⟨.polynomial 46,[449,
    390,
    12,
    411,
    400],⟨areaIndex (0,3,7),true,(120533/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,3,7),true,(120533/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(54803/500000)⟩,
    ⟨areaIndex (1,4,6),true,(26449/200000)⟩,
    ⟨areaIndex (0,6,8),true,(59267/500000)⟩,
    ⟨areaIndex (0,1,8),true,(10861/100000)⟩,
    ⟨areaIndex (4,6,8),true,(17853/62500)⟩,
    ⟨areaIndex (1,7,9),true,(187669/500000)⟩,
    ⟨areaIndex (1,7,8),true,(81077/200000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 47,[16,
    391,
    0,
    399,
    447],⟨areaIndex (3,4,7),true,(25733/250000)⟩⟩,
    .regular ⟨.polynomial 39,[17,
    381,
    15,
    398,
    399],⟨areaIndex (0,4,9),true,(72193/500000)⟩⟩,
    .regular ⟨.polynomial 44,[432,
    1,
    11,
    414,
    429],⟨areaIndex (2,4,7),true,(100087/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[433,
    394,
    10,
    415,
    404],⟨areaIndex (1,3,7),true,(126307/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[434,
    395,
    11,
    416,
    431],⟨areaIndex (2,7,8),true,(97547/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[38,
    10,
    422,
    413,
    429],⟨areaIndex (2,6,8),true,(130493/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    386,
    14,
    403,
    404],⟨areaIndex (1,4,9),true,(4219/31250)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    432] ⟨areaIndex (1,2,3),true,(5973/50000)⟩]
def state47 : List Endpoint := [⟨areaIndex (1,2,3),true,(5973/50000)⟩,
    ⟨areaIndex (1,4,9),true,(4219/31250)⟩,
    ⟨areaIndex (2,6,8),true,(130493/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97547/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(126307/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(100087/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(72193/500000)⟩,
    ⟨areaIndex (3,4,7),true,(25733/250000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    406] ⟨areaIndex (3,4,6),true,(75727/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[461,
    413,
    34,
    460,
    7,
    414,
    394],⟨areaIndex (4,6,9),true,(99651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[459,
    1,
    36,
    458,
    460,
    422,
    7],⟨areaIndex (2,6,7),true,(11723/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[456,
    42,
    35,
    459,
    472,
    3,
    23],⟨areaIndex (1,2,6),true,(66759/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[457,
    43,
    36,
    460,
    468,
    8,
    18],⟨areaIndex (1,6,7),true,(141339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[454,
    41,
    451,
    39,
    28,
    410,
    35],⟨areaIndex (3,6,9),true,(134837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[453,
    394,
    449,
    12,
    471,
    16,
    431],⟨areaIndex (1,6,9),true,(97923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[448,
    423,
    17,
    3,
    22,
    10,
    396],⟨areaIndex (6,7,8),true,(42781/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (6,7,8),true,(42781/250000)⟩,
    ⟨areaIndex (1,6,9),true,(97923/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(134837/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(141339/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(66759/500000)⟩,
    ⟨areaIndex (2,6,7),true,(11723/125000)⟩,
    ⟨areaIndex (4,6,9),true,(99651/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(75727/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[448,
    420,
    17,
    4,
    25,
    13,
    403],⟨areaIndex (4,6,7),true,(33729/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[449,
    421,
    18,
    5,
    23,
    36,
    352],⟨areaIndex (6,7,9),true,(17019/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[447,
    12,
    435,
    6,
    477,
    36,
    32],⟨areaIndex (0,4,6),true,(21417/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[448,
    13,
    436,
    7,
    477,
    36,
    381],⟨areaIndex (0,5,6),true,(18713/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[446,
    43,
    437,
    448,
    41,
    35,
    455],⟨areaIndex (0,6,9),true,(64541/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[443,
    4,
    8,
    23,
    31,
    420,
    412],⟨areaIndex (3,6,8),true,(160759/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[345,
    402,
    437,
    15,
    18,
    21,
    413],⟨areaIndex (3,7,9),true,(9789/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[421,
    403,
    412,
    420,
    483,
    482,
    27],⟨areaIndex (0,1,9),true,(4801/50000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,1,9),true,(4801/50000)⟩,
    ⟨areaIndex (3,7,9),true,(9789/100000)⟩,
    ⟨areaIndex (3,6,8),true,(160759/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(64541/500000)⟩,
    ⟨areaIndex (0,5,6),true,(18713/125000)⟩,
    ⟨areaIndex (0,4,6),true,(21417/125000)⟩,
    ⟨areaIndex (6,7,9),true,(17019/125000)⟩,
    ⟨areaIndex (4,6,7),true,(33729/250000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[422,
    404,
    413,
    421,
    437,
    432,
    18],⟨areaIndex (2,6,9),true,(20051/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[407,
    401,
    405,
    15,
    22,
    14,
    20],⟨areaIndex (2,7,9),true,(9551/100000)⟩⟩,
    .regular ⟨.polynomial 23,[7,
    477,
    434],⟨areaIndex (0,2,4),true,(44667/125000)⟩⟩,
    .regular ⟨.polynomial 24,[7,
    478,
    431],⟨areaIndex (0,2,5),true,(41963/125000)⟩⟩,
    .regular ⟨.polynomial 25,[9,
    476,
    19],⟨areaIndex (0,3,4),true,(41579/100000)⟩⟩,
    .regular ⟨.polynomial 48,[9,
    477,
    383],⟨areaIndex (0,3,5),true,(346533/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[478,
    9,
    16],⟨areaIndex (0,3,9),true,(356919/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[466,
    29,
    411],⟨areaIndex (0,4,8),true,(165193/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,4,8),true,(165193/500000)⟩,
    ⟨areaIndex (0,3,9),true,(356919/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(346533/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(41579/100000)⟩,
    ⟨areaIndex (0,2,5),true,(41963/125000)⟩,
    ⟨areaIndex (0,2,4),true,(44667/125000)⟩,
    ⟨areaIndex (2,7,9),true,(9551/100000)⟩,
    ⟨areaIndex (2,6,9),true,(20051/200000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 45,[470,
    35,
    16],⟨areaIndex (0,7,8),true,(191329/500000)⟩⟩,
    .regular ⟨.polynomial 30,[21,
    18,
    8],⟨areaIndex (1,2,9),true,(20731/62500)⟩⟩,
    .regular ⟨.polynomial 31,[36,
    462,
    25],⟨areaIndex (1,3,4),true,(376699/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[463,
    452,
    13],⟨areaIndex (1,3,8),true,(346759/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[38,
    23,
    19],⟨areaIndex (1,4,7),true,(817/2000)⟩⟩,
    .regular ⟨.polynomial 34,[452,
    30,
    417],⟨areaIndex (1,4,8),true,(20063/62500)⟩⟩,
    .regular ⟨.polynomial 35,[25,
    455,
    22],⟨areaIndex (1,7,8),true,(405463/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[26,
    24,
    21],⟨areaIndex (1,7,9),true,(187707/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,7,9),true,(187707/500000)⟩,
    ⟨areaIndex (1,7,8),true,(405463/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(20063/62500)⟩,
    ⟨areaIndex (1,4,7),true,(817/2000)⟩,
    ⟨areaIndex (1,3,8),true,(346759/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(376699/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(20731/62500)⟩,
    ⟨areaIndex (0,7,8),true,(191329/500000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 37,[420,
    30,
    416],⟨areaIndex (4,6,8),true,(285651/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[500,
    44,
    498,
    9,
    483],⟨areaIndex (0,1,8),true,(108617/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[499,
    1,
    23,
    459,
    466],⟨areaIndex (0,6,8),true,(118539/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[500,
    2,
    24,
    460,
    480],⟨areaIndex (1,4,6),true,(132251/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[501,
    404,
    24,
    461,
    481],⟨areaIndex (1,5,6),true,(109607/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[495,
    436,
    12,
    457,
    446],⟨areaIndex (0,3,7),true,(120547/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[17,
    437,
    0,
    445,
    493],⟨areaIndex (3,4,7),true,(5147/50000)⟩⟩,
    .regular ⟨.polynomial 39,[18,
    427,
    15,
    444,
    445],⟨areaIndex (0,4,9),true,(144393/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,9),true,(144393/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(5147/50000)⟩,
    ⟨areaIndex (0,3,7),true,(120547/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(109607/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(132251/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(118539/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(108617/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(285651/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 44,[478,
    1,
    11,
    460,
    475],⟨areaIndex (2,4,7),true,(100103/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[479,
    440,
    10,
    461,
    450],⟨areaIndex (1,3,7),true,(126327/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[480,
    441,
    11,
    462,
    477],⟨areaIndex (2,7,8),true,(97563/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[39,
    10,
    468,
    459,
    475],⟨areaIndex (2,6,8),true,(130501/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[17,
    432,
    14,
    449,
    450],⟨areaIndex (1,4,9),true,(67507/500000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [19,
    478] ⟨areaIndex (1,2,3),true,(23893/200000)⟩,
    .support 19 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    452] ⟨areaIndex (3,4,6),true,(4733/31250)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[507,
    459,
    35,
    506,
    7,
    460,
    440],⟨areaIndex (4,6,9),true,(24913/250000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,6,9),true,(24913/250000)⟩,
    ⟨areaIndex (3,4,6),true,(4733/31250)⟩,
    ⟨areaIndex (1,2,3),true,(23893/200000)⟩,
    ⟨areaIndex (1,4,9),true,(67507/500000)⟩,
    ⟨areaIndex (2,6,8),true,(130501/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97563/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(126327/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(100103/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[505,
    1,
    37,
    504,
    506,
    468,
    7],⟨areaIndex (2,6,7),true,(46893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[502,
    43,
    36,
    505,
    518,
    3,
    23],⟨areaIndex (1,2,6),true,(66761/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[503,
    44,
    37,
    506,
    514,
    8,
    18],⟨areaIndex (1,6,7),true,(28271/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[500,
    42,
    497,
    40,
    28,
    456,
    36],⟨areaIndex (3,6,9),true,(26971/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,6,false⟩,[499,
    440,
    495,
    12,
    517,
    16,
    477],⟨areaIndex (1,6,9),true,(24481/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[494,
    469,
    17,
    3,
    22,
    10,
    442],⟨areaIndex (6,7,8),true,(85573/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[494,
    466,
    17,
    4,
    25,
    13,
    449],⟨areaIndex (4,6,7),true,(8433/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[495,
    467,
    18,
    5,
    23,
    37,
    398],⟨areaIndex (6,7,9),true,(34043/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (6,7,9),true,(34043/250000)⟩,
    ⟨areaIndex (4,6,7),true,(8433/62500)⟩,
    ⟨areaIndex (6,7,8),true,(85573/500000)⟩,
    ⟨areaIndex (1,6,9),true,(24481/250000)⟩,
    ⟨areaIndex (3,6,9),true,(26971/200000)⟩,
    ⟨areaIndex (1,6,7),true,(28271/200000)⟩,
    ⟨areaIndex (1,2,6),true,(66761/500000)⟩,
    ⟨areaIndex (2,6,7),true,(46893/500000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[493,
    12,
    481,
    6,
    523,
    37,
    32],⟨areaIndex (0,4,6),true,(171343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[494,
    13,
    482,
    7,
    523,
    37,
    427],⟨areaIndex (0,5,6),true,(29941/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[492,
    44,
    483,
    494,
    42,
    35,
    501],⟨areaIndex (0,6,9),true,(12909/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[489,
    4,
    8,
    23,
    31,
    466,
    458],⟨areaIndex (3,6,8),true,(160769/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[391,
    448,
    483,
    15,
    18,
    21,
    459],⟨areaIndex (3,7,9),true,(97893/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[467,
    449,
    458,
    466,
    529,
    528,
    27],⟨areaIndex (0,1,9),true,(48011/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[468,
    450,
    459,
    467,
    40,
    514,
    432],⟨areaIndex (0,5,9),true,(84193/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[469,
    451,
    460,
    468,
    484,
    479,
    19],⟨areaIndex (2,6,9),true,(3133/31250)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,6,9),true,(3133/31250)⟩,
    ⟨areaIndex (0,5,9),true,(84193/500000)⟩,
    ⟨areaIndex (0,1,9),true,(48011/500000)⟩,
    ⟨areaIndex (3,7,9),true,(97893/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160769/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(12909/100000)⟩,
    ⟨areaIndex (0,5,6),true,(29941/200000)⟩,
    ⟨areaIndex (0,4,6),true,(171343/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[454,
    448,
    452,
    16,
    23,
    15,
    21],⟨areaIndex (2,7,9),true,(95517/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[8,
    524,
    481],⟨areaIndex (0,2,4),true,(357343/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[8,
    525,
    478],⟨areaIndex (0,2,5),true,(67141/200000)⟩⟩,
    .regular ⟨.polynomial 25,[10,
    523,
    20],⟨areaIndex (0,3,4),true,(415799/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[10,
    524,
    430],⟨areaIndex (0,3,5),true,(173267/500000)⟩⟩,
    .regular ⟨.polynomial 26,[525,
    10,
    17],⟨areaIndex (0,3,9),true,(71389/200000)⟩⟩,
    .regular ⟨.polynomial 28,[513,
    30,
    458],⟨areaIndex (0,4,8),true,(330393/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[517,
    36,
    17],⟨areaIndex (0,7,8),true,(76537/200000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,7,8),true,(76537/200000)⟩,
    ⟨areaIndex (0,4,8),true,(330393/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(71389/200000)⟩,
    ⟨areaIndex (0,3,5),true,(173267/500000)⟩,
    ⟨areaIndex (0,3,4),true,(415799/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(67141/200000)⟩,
    ⟨areaIndex (0,2,4),true,(357343/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(95517/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 30,[22,
    19,
    8],⟨areaIndex (1,2,9),true,(165851/500000)⟩⟩,
    .regular ⟨.polynomial 31,[37,
    509,
    26],⟨areaIndex (1,3,4),true,(376707/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[510,
    499,
    14],⟨areaIndex (1,3,8),true,(346769/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[39,
    24,
    20],⟨areaIndex (1,4,7),true,(204267/500000)⟩⟩,
    .regular ⟨.polynomial 34,[499,
    31,
    464],⟨areaIndex (1,4,8),true,(160507/500000)⟩⟩,
    .regular ⟨.polynomial 35,[26,
    502,
    23],⟨areaIndex (1,7,8),true,(405501/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[27,
    25,
    22],⟨areaIndex (1,7,9),true,(375451/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[467,
    31,
    463],⟨areaIndex (4,6,8),true,(71413/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,6,8),true,(71413/250000)⟩,
    ⟨areaIndex (1,7,9),true,(375451/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(405501/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(160507/500000)⟩,
    ⟨areaIndex (1,4,7),true,(204267/500000)⟩,
    ⟨areaIndex (1,3,8),true,(346769/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(376707/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(165851/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 7,[545,
    0,
    23,
    505,
    512],⟨areaIndex (0,6,8),true,(118541/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[546,
    1,
    24,
    506,
    526],⟨areaIndex (1,4,6),true,(132253/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[540,
    481,
    10,
    502,
    491],⟨areaIndex (0,3,7),true,(60277/500000)⟩⟩,
    .regular ⟨.polynomial 47,[15,
    482,
    0,
    490,
    538],⟨areaIndex (3,4,7),true,(3217/31250)⟩⟩,
    .regular ⟨.polynomial 39,[16,
    472,
    13,
    489,
    490],⟨areaIndex (0,4,9),true,(36099/250000)⟩⟩,
    .regular ⟨.polynomial 44,[523,
    1,
    9,
    505,
    520],⟨areaIndex (2,4,7),true,(10011/100000)⟩⟩,
    .regular ⟨.polynomial 9,[524,
    485,
    8,
    506,
    495],⟨areaIndex (1,3,7),true,(1974/15625)⟩⟩,
    .regular ⟨.polynomial 9,[525,
    486,
    9,
    507,
    522],⟨areaIndex (2,7,8),true,(9757/100000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,7,8),true,(9757/100000)⟩,
    ⟨areaIndex (1,3,7),true,(1974/15625)⟩,
    ⟨areaIndex (2,4,7),true,(10011/100000)⟩,
    ⟨areaIndex (0,4,9),true,(36099/250000)⟩,
    ⟨areaIndex (3,4,7),true,(3217/31250)⟩,
    ⟨areaIndex (0,3,7),true,(60277/500000)⟩,
    ⟨areaIndex (1,4,6),true,(132253/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(118541/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 10,[38,
    8,
    513,
    504,
    520],⟨areaIndex (2,6,8),true,(16313/125000)⟩⟩,
    .regular ⟨.polynomial 41,[15,
    477,
    12,
    494,
    495],⟨areaIndex (1,4,9),true,(135017/1000000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    523] ⟨areaIndex (1,2,3),true,(119467/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[548,
    44,
    34,
    547,
    549,
    511,
    5],⟨areaIndex (2,6,7),true,(93787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[545,
    40,
    33,
    548,
    561,
    1,
    19],⟨areaIndex (1,2,6),true,(33381/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[546,
    41,
    34,
    549,
    557,
    6,
    14],⟨areaIndex (1,6,7),true,(141363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[543,
    39,
    540,
    37,
    24,
    499,
    33],⟨areaIndex (3,6,9),true,(134863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[536,
    511,
    13,
    2,
    17,
    7,
    484],⟨areaIndex (6,7,8),true,(171157/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8),true,(171157/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(134863/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(141363/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(33381/250000)⟩,
    ⟨areaIndex (2,6,7),true,(93787/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(119467/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(135017/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(16313/125000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[536,
    508,
    59,
    3,
    20,
    10,
    491],⟨areaIndex (4,6,7),true,(134933/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[537,
    509,
    60,
    4,
    18,
    32,
    440],⟨areaIndex (6,7,9),true,(68091/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[535,
    9,
    523,
    5,
    565,
    32,
    27],⟨areaIndex (0,4,6),true,(85673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[533,
    39,
    524,
    535,
    37,
    29,
    542],⟨areaIndex (0,6,9),true,(64547/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[530,
    3,
    6,
    18,
    25,
    507,
    499],⟨areaIndex (3,6,8),true,(80387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[432,
    489,
    524,
    11,
    14,
    17,
    500],⟨areaIndex (3,7,9),true,(19579/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[508,
    490,
    499,
    507,
    523,
    518,
    13],⟨areaIndex (2,6,9),true,(100257/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[493,
    487,
    491,
    55,
    17,
    11,
    15],⟨areaIndex (2,7,9),true,(597/6250)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,7,9),true,(597/6250)⟩,
    ⟨areaIndex (2,6,9),true,(100257/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(19579/200000)⟩,
    ⟨areaIndex (3,6,8),true,(80387/500000)⟩,
    ⟨areaIndex (0,6,9),true,(64547/500000)⟩,
    ⟨areaIndex (0,4,6),true,(85673/500000)⟩,
    ⟨areaIndex (6,7,9),true,(68091/500000)⟩,
    ⟨areaIndex (4,6,7),true,(134933/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 23,[5,
    563,
    520],⟨areaIndex (0,2,4),true,(178673/500000)⟩⟩,
    .regular ⟨.polynomial 25,[6,
    561,
    58],⟨areaIndex (0,3,4),true,(207901/500000)⟩⟩,
    .regular ⟨.polynomial 26,[562,
    6,
    11],⟨areaIndex (0,3,9),true,(356957/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[550,
    22,
    495],⟨areaIndex (0,4,8),true,(82599/250000)⟩⟩,
    .regular ⟨.polynomial 45,[554,
    27,
    12],⟨areaIndex (0,7,8),true,(191349/500000)⟩⟩,
    .regular ⟨.polynomial 30,[16,
    56,
    6],⟨areaIndex (1,2,9),true,(66341/200000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    546,
    63],⟨areaIndex (1,3,4),true,(376709/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[547,
    536,
    10],⟨areaIndex (1,3,8),true,(173387/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (1,3,8),true,(173387/500000)⟩,
    ⟨areaIndex (1,3,4),true,(376709/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(66341/200000)⟩,
    ⟨areaIndex (0,7,8),true,(191349/500000)⟩,
    ⟨areaIndex (0,4,8),true,(82599/250000)⟩,
    ⟨areaIndex (0,3,9),true,(356957/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(207901/500000)⟩,
    ⟨areaIndex (0,2,4),true,(178673/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 42,[30,
    18,
    15],⟨areaIndex (1,4,7),true,(408549/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[536,
    23,
    501],⟨areaIndex (1,4,8),true,(321017/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[20,
    539,
    18],⟨areaIndex (1,7,8),true,(5069/12500)⟩⟩,
    .regular ⟨.polynomial 36,[21,
    62,
    17],⟨areaIndex (1,7,9),true,(375469/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[581,
    36,
    17,
    541,
    548],⟨areaIndex (0,6,8),true,(59271/500000)⟩⟩,
    .regular ⟨.polynomial 7,[582,
    37,
    18,
    542,
    562],⟨areaIndex (1,4,6),true,(66127/500000)⟩⟩,
    .regular ⟨.polynomial 46,[576,
    517,
    9,
    538,
    527],⟨areaIndex (0,3,7),true,(120557/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[13,
    518,
    0,
    526,
    574],⟨areaIndex (3,4,7),true,(51473/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,4,7),true,(51473/500000)⟩,
    ⟨areaIndex (0,3,7),true,(120557/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(66127/500000)⟩,
    ⟨areaIndex (0,6,8),true,(59271/500000)⟩,
    ⟨areaIndex (1,7,9),true,(375469/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(5069/12500)⟩,
    ⟨areaIndex (1,4,8),true,(321017/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(408549/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 39,[14,
    508,
    12,
    525,
    526],⟨areaIndex (0,4,9),true,(144397/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[559,
    1,
    8,
    541,
    556],⟨areaIndex (2,4,7),true,(100113/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[560,
    521,
    7,
    542,
    531],⟨areaIndex (1,3,7),true,(126341/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[561,
    522,
    8,
    543,
    558],⟨areaIndex (2,7,8),true,(48787/500000)⟩⟩,
    .regular ⟨.polynomial 10,[31,
    44,
    549,
    540,
    556],⟨areaIndex (2,6,8),true,(65253/500000)⟩⟩,
    .regular ⟨.polynomial 41,[14,
    513,
    11,
    530,
    531],⟨areaIndex (1,4,9),true,(67509/500000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [16,
    559] ⟨areaIndex (1,2,3),true,(29867/250000)⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[580,
    32,
    27,
    583,
    591,
    4,
    11],⟨areaIndex (1,6,7),true,(141367/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (1,6,7),true,(141367/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(29867/250000)⟩,
    ⟨areaIndex (1,4,9),true,(67509/500000)⟩,
    ⟨areaIndex (2,6,8),true,(65253/500000)⟩,
    ⟨areaIndex (2,7,8),true,(48787/500000)⟩,
    ⟨areaIndex (1,3,7),true,(126341/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(100113/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(144397/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[577,
    31,
    574,
    29,
    21,
    533,
    26],⟨areaIndex (3,6,9),true,(134867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[570,
    545,
    11,
    36,
    14,
    5,
    518],⟨areaIndex (6,7,8),true,(85581/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[570,
    542,
    93,
    37,
    17,
    8,
    525],⟨areaIndex (4,6,7),true,(16867/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[571,
    543,
    94,
    38,
    15,
    27,
    474],⟨areaIndex (6,7,9),true,(68093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[569,
    7,
    557,
    39,
    599,
    27,
    24],⟨areaIndex (0,4,6),true,(171347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[567,
    32,
    558,
    569,
    71,
    26,
    576],⟨areaIndex (0,6,9),true,(16137/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[564,
    3,
    6,
    16,
    22,
    541,
    533],⟨areaIndex (3,6,8),true,(20097/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[466,
    523,
    558,
    9,
    12,
    15,
    534],⟨areaIndex (3,7,9),true,(12237/125000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,7,9),true,(12237/125000)⟩,
    ⟨areaIndex (3,6,8),true,(20097/125000)⟩,
    ⟨areaIndex (0,6,9),true,(16137/125000)⟩,
    ⟨areaIndex (0,4,6),true,(171347/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(68093/500000)⟩,
    ⟨areaIndex (4,6,7),true,(16867/125000)⟩,
    ⟨areaIndex (6,7,8),true,(85581/500000)⟩,
    ⟨areaIndex (3,6,9),true,(134867/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[526,
    520,
    524,
    88,
    14,
    44,
    12],⟨areaIndex (2,7,9),true,(95521/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[4,
    596,
    553],⟨areaIndex (0,2,4),true,(357347/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[5,
    594,
    91],⟨areaIndex (0,3,4),true,(415803/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[595,
    5,
    10],⟨areaIndex (0,3,9),true,(356963/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[583,
    19,
    528],⟨areaIndex (0,4,8),true,(330397/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[587,
    24,
    11],⟨areaIndex (0,7,8),true,(23919/62500)⟩⟩,
    .regular ⟨.polynomial 31,[24,
    578,
    95],⟨areaIndex (1,3,4),true,(37671/100000)⟩⟩,
    .regular ⟨.polynomial 32,[579,
    568,
    8],⟨areaIndex (1,3,8),true,(43347/125000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (1,3,8),true,(43347/125000)⟩,
    ⟨areaIndex (1,3,4),true,(37671/100000)⟩,
    ⟨areaIndex (0,7,8),true,(23919/62500)⟩,
    ⟨areaIndex (0,4,8),true,(330397/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(356963/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(415803/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(357347/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(95521/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 42,[26,
    16,
    13],⟨areaIndex (1,4,7),true,(408557/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[568,
    19,
    533],⟨areaIndex (1,4,8),true,(160509/500000)⟩⟩,
    .regular ⟨.polynomial 35,[18,
    571,
    16],⟨areaIndex (1,7,8),true,(405529/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    94,
    15],⟨areaIndex (1,7,9),true,(375477/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[615,
    31,
    613,
    7,
    598],⟨areaIndex (0,1,8),true,(54311/500000)⟩⟩,
    .regular ⟨.polynomial 46,[607,
    548,
    7,
    569,
    558],⟨areaIndex (0,3,7),true,(120559/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[11,
    549,
    0,
    557,
    605],⟨areaIndex (3,4,7),true,(102947/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[12,
    539,
    10,
    556,
    557],⟨areaIndex (0,4,9),true,(72199/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,4,9),true,(72199/500000)⟩,
    ⟨areaIndex (3,4,7),true,(102947/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(120559/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(54311/500000)⟩,
    ⟨areaIndex (1,7,9),true,(375477/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(405529/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(160509/500000)⟩,
    ⟨areaIndex (1,4,7),true,(408557/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 44,[590,
    1,
    7,
    572,
    587],⟨areaIndex (2,4,7),true,(20023/200000)⟩⟩,
    .regular ⟨.polynomial 9,[591,
    552,
    6,
    573,
    562],⟨areaIndex (1,3,7),true,(126343/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[592,
    553,
    7,
    574,
    589],⟨areaIndex (2,7,8),true,(12197/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[608,
    26,
    21,
    611,
    624,
    28,
    45],⟨areaIndex (1,2,6),true,(5341/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[609,
    27,
    22,
    612,
    620,
    2,
    8],⟨areaIndex (1,6,7),true,(141369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[606,
    26,
    603,
    24,
    17,
    562,
    21],⟨areaIndex (3,6,9),true,(134869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[599,
    574,
    40,
    2,
    11,
    3,
    547],⟨areaIndex (6,7,8),true,(34233/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[599,
    571,
    122,
    3,
    14,
    6,
    554],⟨areaIndex (4,6,7),true,(134937/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,6,7),true,(134937/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(34233/200000)⟩,
    ⟨areaIndex (3,6,9),true,(134869/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(141369/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(5341/40000)⟩,
    ⟨areaIndex (2,7,8),true,(12197/125000)⟩,
    ⟨areaIndex (1,3,7),true,(126343/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(20023/200000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[600,
    572,
    123,
    4,
    12,
    23,
    503],⟨areaIndex (6,7,9),true,(34047/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[595,
    26,
    586,
    597,
    99,
    21,
    604],⟨areaIndex (0,6,9),true,(129097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[592,
    2,
    5,
    44,
    18,
    569,
    561],⟨areaIndex (3,6,8),true,(160777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[569,
    551,
    560,
    568,
    631,
    630,
    14],⟨areaIndex (0,1,9),true,(96023/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[554,
    548,
    552,
    116,
    11,
    72,
    9],⟨areaIndex (2,7,9),true,(47761/500000)⟩⟩,
    .regular ⟨.polynomial 26,[621,
    3,
    7],⟨areaIndex (0,3,9),true,(178483/500000)⟩⟩,
    .regular ⟨.polynomial 28,[609,
    14,
    554],⟨areaIndex (0,4,8),true,(165199/500000)⟩⟩,
    .regular ⟨.polynomial 32,[603,
    592,
    4],⟨areaIndex (1,3,8),true,(346777/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,3,8),true,(346777/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(165199/500000)⟩,
    ⟨areaIndex (0,3,9),true,(178483/500000)⟩,
    ⟨areaIndex (2,7,9),true,(47761/500000)⟩,
    ⟨areaIndex (0,1,9),true,(96023/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(160777/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(129097/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(34047/250000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 42,[50,
    11,
    8],⟨areaIndex (1,4,7),true,(5107/12500)⟩⟩,
    .regular ⟨.polynomial 35,[12,
    594,
    10],⟨areaIndex (1,7,8),true,(202767/500000)⟩⟩,
    .regular ⟨.polynomial 36,[13,
    117,
    9],⟨areaIndex (1,7,9),true,(375481/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[609,
    20,
    2,
    591,
    606],⟨areaIndex (2,4,7),true,(25029/250000)⟩⟩,
    .regular ⟨.polynomial 9,[610,
    571,
    2,
    592,
    581],⟨areaIndex (1,3,7),true,(25269/200000)⟩⟩,
    .regular ⟨.polynomial 9,[611,
    572,
    3,
    593,
    608],⟨areaIndex (2,7,8),true,(97577/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[18,
    94,
    599,
    590,
    606],⟨areaIndex (2,6,8),true,(130507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[628,
    17,
    13,
    631,
    639,
    2,
    4],⟨areaIndex (1,6,7),true,(14137/100000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,6,7),true,(14137/100000)⟩,
    ⟨areaIndex (2,6,8),true,(130507/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(97577/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(25269/200000)⟩,
    ⟨areaIndex (2,4,7),true,(25029/250000)⟩,
    ⟨areaIndex (1,7,9),true,(375481/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(202767/500000)⟩,
    ⟨areaIndex (1,4,7),true,(5107/12500)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[625,
    16,
    622,
    43,
    10,
    581,
    40],⟨areaIndex (3,6,9),true,(13487/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[618,
    593,
    59,
    21,
    7,
    3,
    566],⟨areaIndex (6,7,8),true,(85583/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[618,
    590,
    141,
    22,
    9,
    6,
    573],⟨areaIndex (4,6,7),true,(67469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[619,
    591,
    142,
    23,
    8,
    14,
    522],⟨areaIndex (6,7,9),true,(136189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[614,
    17,
    605,
    616,
    16,
    14,
    623],⟨areaIndex (0,6,9),true,(64549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,8,false⟩,[611,
    2,
    5,
    63,
    13,
    588,
    580],⟨areaIndex (3,6,8),true,(80389/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[588,
    570,
    579,
    587,
    603,
    598,
    7],⟨areaIndex (2,6,9),true,(50129/500000)⟩⟩,
    .regular ⟨.polynomial 26,[639,
    2,
    6],⟨areaIndex (0,3,9),true,(44621/125000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,3,9),true,(44621/125000)⟩,
    ⟨areaIndex (2,6,9),true,(50129/500000)⟩,
    ⟨areaIndex (3,6,8),true,(80389/500000)⟩,
    ⟨areaIndex (0,6,9),true,(64549/500000)⟩,
    ⟨areaIndex (6,7,9),true,(136189/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(67469/500000)⟩,
    ⟨areaIndex (6,7,8),true,(85583/500000)⟩,
    ⟨areaIndex (3,6,9),true,(13487/100000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 45,[630,
    67,
    6],⟨areaIndex (0,7,8),true,(95677/250000)⟩⟩,
    .regular ⟨.polynomial 30,[29,
    132,
    2],⟨areaIndex (1,2,9),true,(331707/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[622,
    611,
    4],⟨areaIndex (1,3,8),true,(173389/500000)⟩⟩,
    .regular ⟨.polynomial 42,[69,
    11,
    8],⟨areaIndex (1,4,7),true,(204281/500000)⟩⟩,
    .regular ⟨.polynomial 35,[12,
    613,
    10],⟨areaIndex (1,7,8),true,(12673/31250)⟩⟩,
    .regular ⟨.polynomial 36,[13,
    136,
    9],⟨areaIndex (1,7,9),true,(375483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[639,
    11,
    636,
    57,
    6,
    595,
    54],⟨areaIndex (3,6,9),true,(134871/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[647,
    10,
    0],⟨areaIndex (0,3,9),true,(356969/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,3,9),true,(356969/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(134871/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(375483/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(12673/31250)⟩,
    ⟨areaIndex (1,4,7),true,(204281/500000)⟩,
    ⟨areaIndex (1,3,8),true,(173389/500000)⟩,
    ⟨areaIndex (1,2,9),true,(331707/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(95677/250000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def bounds : List Endpoint := state71

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage33Coordinates.final_holds S ht hg
  have hs := Context11.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed85 S ht hg hbox hs,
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
  exact h72

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (4,5,8),false,(217362732521/1000000000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound284 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (2,3,4),true,(147929/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound331 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (2,5,9),true,(6071/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound333 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (5,6,9),true,(6071/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound334 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (5,7,9),true,(29831/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound970 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,6,9),true,(24481/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound976 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,5,6),true,(29941/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound983 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,5,9),true,(84193/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound989 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,5),true,(67141/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound993 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,3,5),true,(173267/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1014 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (4,6,8),true,(71413/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1088 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,4,6),true,(171347/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1092 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (3,7,9),true,(12237/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1094 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,2,4),true,(357347/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1097 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,3,4),true,(415803/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1106 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,3,4),true,(37671/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,4,8),true,(160509/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,2,6),true,(5341/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1132 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,1,9),true,(96023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1134 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (2,7,9),true,(47761/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1139 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,4,8),true,(165199/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1161 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (4,6,7),true,(67469/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,6,9),true,(64549/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1173 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,7,8),true,(95677/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1176 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,2,9),true,(331707/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1177 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,3,8),true,(173389/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1179 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,4,7),true,(204281/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1181 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,7,8),true,(12673/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1182 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (1,7,9),true,(375483/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1186 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (3,6,9),true,(134871/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context11.given) :
    (⟨areaIndex (0,3,9),true,(356969/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Areas
