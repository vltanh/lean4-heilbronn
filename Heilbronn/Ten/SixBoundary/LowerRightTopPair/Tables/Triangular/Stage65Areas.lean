module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage64Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage65Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 65 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage65Areas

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

theorem previous64 (hg : AllHold (SFact.Holds W) Context23.given) :
    AllHold (SFact.Holds W) Context22.given := by
  have hn : Context22.given.all (Context23.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),false,(2001798839/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,5) true false [((1),[1,5]),
    ((-1),[0,1])] (2001798839/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(161122893363/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (161122893363/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(139741/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound28 S ht (previous64 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound30 S ht (previous64 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(148361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound38 S ht (previous64 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(13444336789/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (13444336789/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound46 S ht (previous64 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound50 S ht (previous64 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,9)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(75757/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound68 S ht (previous64 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound76 S ht (previous64 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound79 S ht (previous64 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(511/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound84 S ht (previous64 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),false,(131839568457/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,6) true false [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3])] (131839568457/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(324631365879/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (324631365879/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(31107/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound108 S ht (previous64 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),false,(1476631361/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,7) false false [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5])] (1476631361/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,9)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(511/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound122 S ht (previous64 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(197591636531/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (197591636531/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound152 S ht (previous64 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound157 S ht (previous64 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(10501/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound158 S ht (previous64 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(5483822669/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (5483822669/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound213 S ht (previous64 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound222 S ht (previous64 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage64Areas.bound225 S ht (previous64 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage65Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩,
    ⟨areaIndex (5,7,8),false,(21803/25000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(546217951069/1000000000000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),false,(5483822669/12500000000)⟩,
    ⟨areaIndex (2,6,9),true,(10501/100000)⟩,
    ⟨areaIndex (2,6,8),false,(820897/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(197591636531/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(511/4000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(279/1000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,7),false,(1476631361/1562500000)⟩,
    ⟨areaIndex (1,5,7),true,(31107/100000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),false,(324631365879/500000000000)⟩,
    ⟨areaIndex (1,3,8),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),false,(131839568457/200000000000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,2,9),true,(511/4000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),false,(541239/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(31107/100000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(75757/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,8),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(13444336789/20000000000)⟩,
    ⟨areaIndex (0,3,8),true,(148361/500000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(139741/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,8),false,(161122893363/200000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),false,(2001798839/5000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,2,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,3,8) 9
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (0,7,8) 9
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (2,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (2,6,8) 9
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .fan (5,7,8) 9
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨8,0,1,5,9⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,1,5,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨5,1,2,6,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨1,2,5,7,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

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

def relation12 : Relation := .plucker ⟨9,1,5,6,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def terms13 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(2,6,8),
    (3,6,8)]),
    ((1023/1000),[(2,6,8)]),
    ((1023/1000),[(2,3,6)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation17 : Relation := .affine (0,2,8,9)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,3,4,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,5,6,8)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,7,8,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,2,5,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,5,6,7)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,5,6,9)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (2,5,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (2,6,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (3,5,8,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (5,7,8,9)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨1,2,3,5,8⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (0,4,6,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (2,4,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (0,3,8,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (0,5,6,9)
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[72,
    24,
    56],⟨areaIndex (0,2,8),true,(325741/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[68,
    14,
    57],⟨areaIndex (0,3,9),false,(486217/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[59,
    2,
    58],⟨areaIndex (0,7,8),true,(168757/500000)⟩⟩,
    .regular ⟨.polynomial 3,[31,
    6,
    27],⟨areaIndex (2,5,8),true,(145381/500000)⟩⟩,
    .regular ⟨.polynomial 4,[30,
    5,
    28],⟨areaIndex (2,6,8),true,(29101/100000)⟩⟩,
    .regular ⟨.polynomial 5,[9,
    5,
    8],⟨areaIndex (5,7,8),true,(148629/500000)⟩⟩,
    .regular ⟨.polynomial 6,[68,
    42,
    62,
    47,
    83],⟨areaIndex (5,8,9),true,(11219/100000)⟩⟩,
    .regular ⟨.polynomial 7,[67,
    43,
    63,
    46,
    9],⟨areaIndex (0,1,9),true,(144629/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,9),true,(144629/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(11219/100000)⟩,
    ⟨areaIndex (5,7,8),true,(148629/500000)⟩,
    ⟨areaIndex (2,6,8),true,(29101/100000)⟩,
    ⟨areaIndex (2,5,8),true,(145381/500000)⟩,
    ⟨areaIndex (0,7,8),true,(168757/500000)⟩,
    ⟨areaIndex (0,3,9),false,(486217/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(325741/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[52,
    4,
    49,
    37,
    61],⟨areaIndex (5,6,8),true,(25157/200000)⟩⟩,
    .regular ⟨.polynomial 9,[63,
    47,
    60,
    50,
    51],⟨areaIndex (1,2,8),true,(98793/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[57,
    51,
    56,
    53,
    59],⟨areaIndex (1,7,8),true,(4829/50000)⟩⟩,
    .regular ⟨.polynomial 11,[52,
    25,
    0,
    29,
    16],⟨areaIndex (1,3,8),true,(5239/50000)⟩⟩,
    .regular ⟨.polynomial 12,[51,
    13,
    48,
    18,
    14],⟨areaIndex (1,6,9),true,(96419/1000000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [12,
    80] ⟨areaIndex (0,2,3),true,(22339/200000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [44,
    36] ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    32] ⟨areaIndex (2,3,5),true,(124889/1000000)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,5),true,(124889/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(22339/200000)⟩,
    ⟨areaIndex (1,6,9),true,(96419/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(5239/50000)⟩,
    ⟨areaIndex (1,7,8),true,(4829/50000)⟩,
    ⟨areaIndex (1,2,8),true,(98793/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(25157/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [11,
    31] ⟨areaIndex (2,3,6),true,(33907/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,0,5,false⟩,[94,
    53,
    73,
    9,
    96,
    78],⟨areaIndex (0,5,9),false,(716983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[93,
    47,
    81,
    92,
    89,
    3,
    41],⟨areaIndex (3,4,6),true,(1007/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[1,
    25,
    77,
    82,
    99,
    73,
    69],⟨areaIndex (1,2,6),true,(125793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[2,
    26,
    78,
    83,
    98,
    63,
    57],⟨areaIndex (1,6,7),true,(125793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[74,
    50,
    65,
    1,
    11,
    61],⟨areaIndex (1,6,8),false,(146321/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    23,
    58,
    9,
    77,
    5,
    56],⟨areaIndex (2,3,9),true,(49209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[45,
    32,
    36,
    44,
    9,
    99,
    22],⟨areaIndex (0,2,9),true,(179719/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,9),true,(179719/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(49209/500000)⟩,
    ⟨areaIndex (1,6,8),false,(146321/200000)⟩,
    ⟨areaIndex (1,6,7),true,(125793/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(125793/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(1007/8000)⟩,
    ⟨areaIndex (0,5,9),false,(716983/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(33907/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[46,
    33,
    37,
    45,
    93,
    89,
    21],⟨areaIndex (0,7,9),true,(174659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[47,
    34,
    38,
    46,
    9,
    57,
    21],⟨areaIndex (2,5,9),true,(33491/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[48,
    35,
    39,
    47,
    9,
    57,
    21],⟨areaIndex (2,6,9),true,(33981/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[49,
    36,
    40,
    48,
    47,
    39,
    18],⟨areaIndex (5,6,9),true,(3089/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[50,
    37,
    41,
    49,
    47,
    39,
    22],⟨areaIndex (5,7,9),true,(25887/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[46,
    22,
    42,
    45,
    84,
    83,
    19],⟨areaIndex (1,2,9),true,(64337/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[47,
    23,
    43,
    46,
    77,
    73,
    19],⟨areaIndex (1,7,9),true,(128321/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[87,
    7,
    55],⟨areaIndex (0,2,8),true,(365719/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,8),true,(365719/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(128321/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(64337/500000)⟩,
    ⟨areaIndex (5,7,9),true,(25887/200000)⟩,
    ⟨areaIndex (5,6,9),true,(3089/31250)⟩,
    ⟨areaIndex (2,6,9),true,(33981/250000)⟩,
    ⟨areaIndex (2,5,9),true,(33491/250000)⟩,
    ⟨areaIndex (0,7,9),true,(174659/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 18,[98,
    102,
    13],⟨areaIndex (0,3,4),true,(499/1600)⟩⟩,
    .regular ⟨.polynomial 19,[96,
    92,
    24],⟨areaIndex (0,5,8),true,(62357/200000)⟩⟩,
    .regular ⟨.polynomial 20,[90,
    9,
    34],⟨areaIndex (0,7,8),true,(360659/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[79,
    15,
    64],⟨areaIndex (1,2,5),true,(311793/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[80,
    15,
    43],⟨areaIndex (1,5,7),true,(311793/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[81,
    24,
    9],⟨areaIndex (1,5,9),true,(288267/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[62,
    12,
    31],⟨areaIndex (2,5,8),true,(169577/500000)⟩⟩,
    .regular ⟨.polynomial 25,[63,
    12,
    40],⟨areaIndex (2,6,8),true,(80481/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,8),true,(80481/250000)⟩,
    ⟨areaIndex (2,5,8),true,(169577/500000)⟩,
    ⟨areaIndex (1,5,9),true,(288267/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(311793/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(311793/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(360659/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(62357/200000)⟩,
    ⟨areaIndex (0,3,4),true,(499/1600)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 26,[53,
    56,
    33],⟨areaIndex (3,5,8),true,(29819/100000)⟩⟩,
    .regular ⟨.polynomial 27,[34,
    12,
    41],⟨areaIndex (5,7,8),true,(2677/8000)⟩⟩,
    .regular ⟨.polynomial 6,[8,
    78,
    98,
    83,
    119],⟨areaIndex (5,8,9),true,(57987/500000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    64,
    107,
    20,
    41],⟨areaIndex (2,4,9),true,(96369/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[117,
    58,
    9,
    79,
    69],⟨areaIndex (0,3,7),true,(96169/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[100,
    86,
    9,
    33,
    94],⟨areaIndex (1,2,8),true,(100449/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[90,
    7,
    87,
    75,
    99],⟨areaIndex (5,6,8),true,(131973/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[94,
    88,
    35,
    10,
    96],⟨areaIndex (1,7,8),true,(100449/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,8),true,(100449/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(131973/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(100449/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(96169/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(96369/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(57987/500000)⟩,
    ⟨areaIndex (5,7,8),true,(2677/8000)⟩,
    ⟨areaIndex (3,5,8),true,(29819/100000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 11,[89,
    62,
    0,
    7,
    53],⟨areaIndex (1,3,8),true,(27057/250000)⟩⟩,
    .regular ⟨.polynomial 12,[11,
    50,
    85,
    21,
    51],⟨areaIndex (1,6,9),true,(100337/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[34,
    64,
    85,
    9,
    83],⟨areaIndex (3,5,7),true,(24891/250000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [19,
    118] ⟨areaIndex (0,2,3),true,(125403/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [13,
    69] ⟨areaIndex (2,3,5),true,(72837/500000)⟩,
    .support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [13,
    68] ⟨areaIndex (2,3,6),true,(37509/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[129,
    83,
    117,
    128,
    21,
    39,
    77],⟨areaIndex (3,4,6),true,(1978/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[130,
    84,
    118,
    129,
    119,
    11,
    65],⟨areaIndex (4,6,9),true,(1886/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,9),true,(1886/15625)⟩,
    ⟨areaIndex (3,4,6),true,(1978/15625)⟩,
    ⟨areaIndex (2,3,6),true,(37509/250000)⟩,
    ⟨areaIndex (2,3,5),true,(72837/500000)⟩,
    ⟨areaIndex (0,2,3),true,(125403/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(24891/250000)⟩,
    ⟨areaIndex (1,6,9),true,(100337/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(27057/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[38,
    28,
    114,
    119,
    136,
    20,
    26],⟨areaIndex (1,2,6),true,(63003/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[39,
    29,
    115,
    120,
    135,
    20,
    26],⟨areaIndex (1,6,7),true,(125961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[111,
    87,
    102,
    1,
    12,
    98],⟨areaIndex (1,6,8),false,(731393/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    60,
    95,
    9,
    114,
    5,
    93],⟨areaIndex (2,3,9),true,(25063/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[82,
    69,
    73,
    81,
    8,
    136,
    28],⟨areaIndex (0,2,9),true,(48917/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[83,
    70,
    74,
    82,
    16,
    126,
    26],⟨areaIndex (0,7,9),true,(90413/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[84,
    71,
    75,
    83,
    9,
    94,
    23],⟨areaIndex (2,5,9),true,(2286/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[85,
    72,
    76,
    84,
    9,
    94,
    23],⟨areaIndex (2,6,9),true,(18001/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,9),true,(18001/125000)⟩,
    ⟨areaIndex (2,5,9),true,(2286/15625)⟩,
    ⟨areaIndex (0,7,9),true,(90413/500000)⟩,
    ⟨areaIndex (0,2,9),true,(48917/250000)⟩,
    ⟨areaIndex (2,3,9),true,(25063/250000)⟩,
    ⟨areaIndex (1,6,8),false,(731393/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(125961/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(63003/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[86,
    73,
    77,
    85,
    84,
    76,
    17],⟨areaIndex (5,6,9),true,(99951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[87,
    74,
    78,
    86,
    14,
    76,
    23],⟨areaIndex (5,7,9),true,(137271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[83,
    23,
    79,
    82,
    121,
    30,
    20],⟨areaIndex (1,2,9),true,(129053/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[84,
    24,
    80,
    83,
    114,
    30,
    19],⟨areaIndex (1,7,9),true,(129053/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[124,
    7,
    92],⟨areaIndex (0,2,8),true,(95417/250000)⟩⟩,
    .regular ⟨.polynomial 18,[135,
    139,
    14],⟨areaIndex (0,3,4),true,(19537/62500)⟩⟩,
    .regular ⟨.polynomial 32,[136,
    128,
    14],⟨areaIndex (0,4,9),true,(19169/62500)⟩⟩,
    .regular ⟨.polynomial 19,[134,
    130,
    24],⟨areaIndex (0,5,8),true,(317973/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,8),true,(317973/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(19169/62500)⟩,
    ⟨areaIndex (0,3,4),true,(19537/62500)⟩,
    ⟨areaIndex (0,2,8),true,(95417/250000)⟩,
    ⟨areaIndex (1,7,9),true,(129053/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(129053/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(137271/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(99951/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 20,[128,
    10,
    72],⟨areaIndex (0,7,8),true,(183413/500000)⟩⟩,
    .regular ⟨.polynomial 21,[117,
    16,
    102],⟨areaIndex (1,2,5),true,(156003/500000)⟩⟩,
    .regular ⟨.polynomial 22,[118,
    16,
    81],⟨areaIndex (1,5,7),true,(311961/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[119,
    25,
    10],⟨areaIndex (1,5,9),true,(36661/125000)⟩⟩,
    .regular ⟨.polynomial 33,[100,
    32,
    85],⟨areaIndex (2,4,8),true,(282369/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[101,
    14,
    34],⟨areaIndex (2,5,8),true,(177639/500000)⟩⟩,
    .regular ⟨.polynomial 25,[102,
    14,
    79],⟨areaIndex (2,6,8),true,(41251/125000)⟩⟩,
    .regular ⟨.polynomial 26,[92,
    95,
    36],⟨areaIndex (3,5,8),true,(150987/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,5,8),true,(150987/500000)⟩,
    ⟨areaIndex (2,6,8),true,(41251/125000)⟩,
    ⟨areaIndex (2,5,8),true,(177639/500000)⟩,
    ⟨areaIndex (2,4,8),true,(282369/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(36661/125000)⟩,
    ⟨areaIndex (1,5,7),true,(311961/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(156003/500000)⟩,
    ⟨areaIndex (0,7,8),true,(183413/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 27,[37,
    14,
    80],⟨areaIndex (5,7,8),true,(69249/200000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    117,
    137,
    122,
    158],⟨areaIndex (5,8,9),true,(116689/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[21,
    103,
    11,
    22,
    80],⟨areaIndex (2,4,9),true,(12583/125000)⟩⟩,
    .regular ⟨.polynomial 34,[31,
    97,
    151,
    118,
    116],⟨areaIndex (0,3,7),true,(4967/50000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    97,
    140,
    105,
    92],⟨areaIndex (0,3,9),true,(110841/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[140,
    126,
    11,
    36,
    134],⟨areaIndex (1,2,8),true,(20317/200000)⟩⟩,
    .regular ⟨.polynomial 8,[130,
    8,
    127,
    115,
    139],⟨areaIndex (5,6,8),true,(26807/200000)⟩⟩,
    .regular ⟨.polynomial 10,[134,
    128,
    38,
    12,
    136],⟨areaIndex (1,7,8),true,(5079/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,7,8),true,(5079/50000)⟩,
    ⟨areaIndex (5,6,8),true,(26807/200000)⟩,
    ⟨areaIndex (1,2,8),true,(20317/200000)⟩,
    ⟨areaIndex (0,3,9),true,(110841/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(4967/50000)⟩,
    ⟨areaIndex (2,4,9),true,(12583/125000)⟩,
    ⟨areaIndex (5,8,9),true,(116689/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(69249/200000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 11,[129,
    102,
    0,
    8,
    93],⟨areaIndex (1,3,8),true,(21811/200000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    90,
    125,
    24,
    91],⟨areaIndex (1,6,9),true,(25481/250000)⟩⟩,
    .regular ⟨.polynomial 31,[37,
    104,
    125,
    10,
    123],⟨areaIndex (3,5,7),true,(52673/500000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [22,
    158] ⟨areaIndex (0,2,3),true,(16359/125000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    114] ⟨areaIndex (2,3,4),true,(138461/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    110] ⟨areaIndex (2,3,5),true,(763/5000)⟩,
    .support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    109] ⟨areaIndex (2,3,6),true,(38451/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[170,
    124,
    158,
    169,
    25,
    2,
    118],⟨areaIndex (3,4,6),true,(25379/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6),true,(25379/200000)⟩,
    ⟨areaIndex (2,3,6),true,(38451/250000)⟩,
    ⟨areaIndex (2,3,5),true,(763/5000)⟩,
    ⟨areaIndex (2,3,4),true,(138461/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(16359/125000)⟩,
    ⟨areaIndex (3,5,7),true,(52673/500000)⟩,
    ⟨areaIndex (1,6,9),true,(25481/250000)⟩,
    ⟨areaIndex (1,3,8),true,(21811/200000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[171,
    125,
    159,
    170,
    25,
    13,
    106],⟨areaIndex (4,6,9),true,(30327/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[79,
    32,
    155,
    160,
    177,
    23,
    30],⟨areaIndex (1,2,6),true,(126083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[80,
    33,
    156,
    161,
    176,
    23,
    30],⟨areaIndex (1,6,7),true,(126077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[152,
    128,
    143,
    1,
    13,
    139],⟨areaIndex (1,6,8),false,(45703/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    101,
    136,
    10,
    155,
    5,
    134],⟨areaIndex (2,3,9),true,(100733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[123,
    110,
    114,
    122,
    9,
    177,
    32],⟨areaIndex (0,2,9),true,(202031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[124,
    111,
    115,
    123,
    18,
    167,
    29],⟨areaIndex (0,7,9),true,(36793/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[125,
    112,
    116,
    124,
    9,
    135,
    25],⟨areaIndex (2,5,9),true,(30083/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,9),true,(30083/200000)⟩,
    ⟨areaIndex (0,7,9),true,(36793/200000)⟩,
    ⟨areaIndex (0,2,9),true,(202031/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(100733/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(45703/62500)⟩,
    ⟨areaIndex (1,6,7),true,(126077/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126083/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30327/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[126,
    113,
    117,
    125,
    9,
    135,
    25],⟨areaIndex (2,6,9),true,(146123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[127,
    114,
    118,
    126,
    125,
    117,
    18],⟨areaIndex (5,6,9),true,(100319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[128,
    115,
    119,
    127,
    15,
    117,
    25],⟨areaIndex (5,7,9),true,(1123/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[124,
    25,
    120,
    123,
    162,
    33,
    21],⟨areaIndex (1,2,9),true,(32317/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[125,
    26,
    121,
    124,
    155,
    33,
    20],⟨areaIndex (1,7,9),true,(6463/50000)⟩⟩,
    .regular ⟨.polynomial 17,[165,
    7,
    133],⟨areaIndex (0,2,8),true,(388031/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[176,
    180,
    14],⟨areaIndex (0,3,4),true,(62579/200000)⟩⟩,
    .regular ⟨.polynomial 36,[167,
    26,
    124],⟨areaIndex (0,3,8),true,(296841/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,8),true,(296841/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(62579/200000)⟩,
    ⟨areaIndex (0,2,8),true,(388031/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(6463/50000)⟩,
    ⟨areaIndex (1,2,9),true,(32317/250000)⟩,
    ⟨areaIndex (5,7,9),true,(1123/8000)⟩,
    ⟨areaIndex (5,6,9),true,(100319/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(146123/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 32,[178,
    170,
    15],⟨areaIndex (0,4,9),true,(76827/250000)⟩⟩,
    .regular ⟨.polynomial 19,[176,
    172,
    26],⟨areaIndex (0,5,8),true,(64007/200000)⟩⟩,
    .regular ⟨.polynomial 20,[170,
    11,
    114],⟨areaIndex (0,7,8),true,(73993/200000)⟩⟩,
    .regular ⟨.polynomial 21,[159,
    17,
    144],⟨areaIndex (1,2,5),true,(312083/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[160,
    17,
    123],⟨areaIndex (1,5,7),true,(312077/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[161,
    27,
    11],⟨areaIndex (1,5,9),true,(295243/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[142,
    35,
    127],⟨areaIndex (2,4,8),true,(35833/125000)⟩⟩,
    .regular ⟨.polynomial 24,[143,
    15,
    37],⟨areaIndex (2,5,8),true,(45013/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,8),true,(45013/125000)⟩,
    ⟨areaIndex (2,4,8),true,(35833/125000)⟩,
    ⟨areaIndex (1,5,9),true,(295243/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(312077/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312083/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(73993/200000)⟩,
    ⟨areaIndex (0,5,8),true,(64007/200000)⟩,
    ⟨areaIndex (0,4,9),true,(76827/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 25,[144,
    15,
    121],⟨areaIndex (2,6,8),true,(332123/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[134,
    137,
    39],⟨areaIndex (3,5,8),true,(302689/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    15,
    122],⟨areaIndex (5,7,8),true,(21879/62500)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    159,
    179,
    164,
    200],⟨areaIndex (5,8,9),true,(116927/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    145,
    11,
    23,
    122],⟨areaIndex (2,4,9),true,(10231/100000)⟩⟩,
    .regular ⟨.polynomial 34,[33,
    139,
    13,
    160,
    158],⟨areaIndex (0,3,7),true,(20131/200000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    139,
    182,
    147,
    134],⟨areaIndex (0,3,9),true,(111009/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[182,
    168,
    11,
    38,
    176],⟨areaIndex (1,2,8),true,(101861/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,2,8),true,(101861/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(111009/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(20131/200000)⟩,
    ⟨areaIndex (2,4,9),true,(10231/100000)⟩,
    ⟨areaIndex (5,8,9),true,(116927/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(21879/62500)⟩,
    ⟨areaIndex (3,5,8),true,(302689/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(332123/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 8,[172,
    8,
    169,
    157,
    181],⟨areaIndex (5,6,8),true,(33663/250000)⟩⟩,
    .regular ⟨.polynomial 10,[176,
    170,
    40,
    12,
    178],⟨areaIndex (1,7,8),true,(5093/50000)⟩⟩,
    .regular ⟨.polynomial 11,[171,
    144,
    0,
    8,
    135],⟨areaIndex (1,3,8),true,(27309/250000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    132,
    167,
    25,
    133],⟨areaIndex (1,6,9),true,(51263/500000)⟩⟩,
    .regular ⟨.polynomial 31,[38,
    146,
    167,
    10,
    165],⟨areaIndex (3,5,7),true,(13393/125000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    200] ⟨areaIndex (0,2,3),true,(66527/500000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    156] ⟨areaIndex (2,3,4),true,(140567/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    152] ⟨areaIndex (2,3,5),true,(154673/1000000)⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,5),true,(154673/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(140567/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(66527/500000)⟩,
    ⟨areaIndex (3,5,7),true,(13393/125000)⟩,
    ⟨areaIndex (1,6,9),true,(51263/500000)⟩,
    ⟨areaIndex (1,3,8),true,(27309/250000)⟩,
    ⟨areaIndex (1,7,8),true,(5093/50000)⟩,
    ⟨areaIndex (5,6,8),true,(33663/250000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    151] ⟨areaIndex (2,3,6),true,(15479/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[212,
    166,
    200,
    211,
    26,
    2,
    160],⟨areaIndex (3,4,6),true,(127203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[213,
    167,
    201,
    212,
    25,
    13,
    148],⟨areaIndex (4,6,9),true,(30399/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[121,
    33,
    197,
    202,
    219,
    23,
    31],⟨areaIndex (1,2,6),true,(126121/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[122,
    34,
    198,
    203,
    218,
    23,
    31],⟨areaIndex (1,6,7),true,(126119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[194,
    170,
    185,
    1,
    13,
    181],⟨areaIndex (1,6,8),false,(731213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    143,
    178,
    10,
    197,
    5,
    176],⟨areaIndex (2,3,9),true,(50429/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[165,
    152,
    156,
    164,
    9,
    219,
    33],⟨areaIndex (0,2,9),true,(204569/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,9),true,(204569/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(50429/500000)⟩,
    ⟨areaIndex (1,6,8),false,(731213/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(126119/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126121/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30399/250000)⟩,
    ⟨areaIndex (3,4,6),true,(127203/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(15479/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[166,
    153,
    157,
    165,
    18,
    209,
    29],⟨areaIndex (0,7,9),true,(185371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[167,
    154,
    158,
    166,
    9,
    177,
    25],⟨areaIndex (2,5,9),true,(75823/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[168,
    155,
    159,
    167,
    9,
    177,
    25],⟨areaIndex (2,6,9),true,(36669/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[169,
    156,
    160,
    168,
    167,
    159,
    18],⟨areaIndex (5,6,9),true,(100429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[170,
    157,
    161,
    169,
    15,
    159,
    25],⟨areaIndex (5,7,9),true,(141377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[166,
    25,
    162,
    165,
    204,
    33,
    21],⟨areaIndex (1,2,9),true,(32331/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[167,
    26,
    163,
    166,
    197,
    33,
    20],⟨areaIndex (1,7,9),true,(129323/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[207,
    7,
    175],⟨areaIndex (0,2,8),true,(390569/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,2,8),true,(390569/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(129323/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(32331/250000)⟩,
    ⟨areaIndex (5,7,9),true,(141377/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(100429/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(36669/250000)⟩,
    ⟨areaIndex (2,5,9),true,(75823/500000)⟩,
    ⟨areaIndex (0,7,9),true,(185371/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 18,[218,
    222,
    14],⟨areaIndex (0,3,4),true,(313203/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[209,
    26,
    166],⟨areaIndex (0,3,8),true,(297009/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[220,
    212,
    15],⟨areaIndex (0,4,9),true,(76899/250000)⟩⟩,
    .regular ⟨.polynomial 19,[218,
    214,
    26],⟨areaIndex (0,5,8),true,(80163/250000)⟩⟩,
    .regular ⟨.polynomial 20,[212,
    11,
    156],⟨areaIndex (0,7,8),true,(371371/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[201,
    17,
    186],⟨areaIndex (1,2,5),true,(312121/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[202,
    17,
    165],⟨areaIndex (1,5,7),true,(312119/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[203,
    27,
    11],⟨areaIndex (1,5,9),true,(59191/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,5,9),true,(59191/200000)⟩,
    ⟨areaIndex (1,5,7),true,(312119/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312121/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(371371/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(80163/250000)⟩,
    ⟨areaIndex (0,4,9),true,(76899/250000)⟩,
    ⟨areaIndex (0,3,8),true,(297009/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(313203/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 33,[184,
    35,
    169],⟨areaIndex (2,4,8),true,(28831/100000)⟩⟩,
    .regular ⟨.polynomial 24,[185,
    15,
    37],⟨areaIndex (2,5,8),true,(361573/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[186,
    15,
    163],⟨areaIndex (2,6,8),true,(83169/250000)⟩⟩,
    .regular ⟨.polynomial 26,[176,
    179,
    39],⟨areaIndex (3,5,8),true,(302927/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    15,
    164],⟨areaIndex (5,7,8),true,(43913/125000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    201,
    221,
    206,
    242],⟨areaIndex (5,8,9),true,(58499/500000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    187,
    11,
    23,
    164],⟨areaIndex (2,4,9),true,(51467/500000)⟩⟩,
    .regular ⟨.polynomial 34,[33,
    181,
    13,
    202,
    200],⟨areaIndex (0,3,7),true,(12651/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,7),true,(12651/125000)⟩,
    ⟨areaIndex (2,4,9),true,(51467/500000)⟩,
    ⟨areaIndex (5,8,9),true,(58499/500000)⟩,
    ⟨areaIndex (5,7,8),true,(43913/125000)⟩,
    ⟨areaIndex (3,5,8),true,(302927/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(83169/250000)⟩,
    ⟨areaIndex (2,5,8),true,(361573/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(28831/100000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 35,[13,
    181,
    224,
    189,
    176],⟨areaIndex (0,3,9),true,(111089/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[224,
    210,
    11,
    38,
    218],⟨areaIndex (1,2,8),true,(25481/250000)⟩⟩,
    .regular ⟨.polynomial 8,[214,
    8,
    211,
    199,
    223],⟨areaIndex (5,6,8),true,(3371/25000)⟩⟩,
    .regular ⟨.polynomial 10,[218,
    212,
    40,
    12,
    220],⟨areaIndex (1,7,8),true,(25481/250000)⟩⟩,
    .regular ⟨.polynomial 11,[213,
    186,
    0,
    8,
    177],⟨areaIndex (1,3,8),true,(54643/500000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    174,
    209,
    25,
    175],⟨areaIndex (1,6,9),true,(102739/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[38,
    188,
    209,
    10,
    207],⟨areaIndex (3,5,7),true,(13461/125000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    242] ⟨areaIndex (0,2,3),true,(33481/250000)⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,3),true,(33481/250000)⟩,
    ⟨areaIndex (3,5,7),true,(13461/125000)⟩,
    ⟨areaIndex (1,6,9),true,(102739/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(54643/500000)⟩,
    ⟨areaIndex (1,7,8),true,(25481/250000)⟩,
    ⟨areaIndex (5,6,8),true,(3371/25000)⟩,
    ⟨areaIndex (1,2,8),true,(25481/250000)⟩,
    ⟨areaIndex (0,3,9),true,(111089/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    198] ⟨areaIndex (2,3,4),true,(70687/500000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    194] ⟨areaIndex (2,3,5),true,(19413/125000)⟩,
    .support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    193] ⟨areaIndex (2,3,6),true,(155047/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[254,
    208,
    242,
    253,
    26,
    2,
    202],⟨areaIndex (3,4,6),true,(25469/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[255,
    209,
    243,
    254,
    11,
    37,
    196],⟨areaIndex (3,6,9),true,(48159/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[256,
    210,
    244,
    255,
    26,
    14,
    191],⟨areaIndex (4,6,9),true,(121713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[164,
    34,
    240,
    245,
    262,
    24,
    32],⟨areaIndex (1,2,6),true,(126133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[165,
    35,
    241,
    246,
    261,
    24,
    32],⟨areaIndex (1,6,7),true,(126133/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,7),true,(126133/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126133/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(121713/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(48159/500000)⟩,
    ⟨areaIndex (3,4,6),true,(25469/200000)⟩,
    ⟨areaIndex (2,3,6),true,(155047/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(19413/125000)⟩,
    ⟨areaIndex (2,3,4),true,(70687/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[237,
    213,
    228,
    1,
    14,
    224],⟨areaIndex (1,6,8),false,(146241/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    186,
    221,
    11,
    240,
    6,
    219],⟨areaIndex (2,3,9),true,(100891/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[208,
    195,
    199,
    207,
    10,
    262,
    34],⟨areaIndex (0,2,9),true,(102791/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[209,
    196,
    200,
    208,
    19,
    252,
    30],⟨areaIndex (0,7,9),true,(92989/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[210,
    197,
    201,
    209,
    10,
    220,
    26],⟨areaIndex (2,5,9),true,(152021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[211,
    198,
    202,
    210,
    10,
    220,
    26],⟨areaIndex (2,6,9),true,(7341/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[212,
    199,
    203,
    211,
    210,
    202,
    19],⟨areaIndex (5,6,9),true,(100463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[213,
    200,
    204,
    212,
    16,
    202,
    26],⟨areaIndex (5,7,9),true,(28339/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,7,9),true,(28339/200000)⟩,
    ⟨areaIndex (5,6,9),true,(100463/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(7341/50000)⟩,
    ⟨areaIndex (2,5,9),true,(152021/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(92989/500000)⟩,
    ⟨areaIndex (0,2,9),true,(102791/500000)⟩,
    ⟨areaIndex (2,3,9),true,(100891/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(146241/200000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[209,
    26,
    205,
    208,
    247,
    34,
    22],⟨areaIndex (1,2,9),true,(6467/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[210,
    27,
    206,
    209,
    240,
    34,
    21],⟨areaIndex (1,7,9),true,(6467/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,6),9,1,3,true⟩,[209,
    195,
    207,
    13,
    242,
    239],⟨areaIndex (1,3,9),false,(54521/100000)⟩⟩,
    .regular ⟨.polynomial 17,[251,
    8,
    219],⟨areaIndex (0,2,8),true,(195791/500000)⟩⟩,
    .regular ⟨.polynomial 18,[262,
    266,
    16],⟨areaIndex (0,3,4),true,(62669/200000)⟩⟩,
    .regular ⟨.polynomial 36,[253,
    28,
    210],⟨areaIndex (0,3,8),true,(297089/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[264,
    256,
    16],⟨areaIndex (0,4,9),true,(307713/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[262,
    258,
    28],⟨areaIndex (0,5,8),true,(8021/25000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,8),true,(8021/25000)⟩,
    ⟨areaIndex (0,4,9),true,(307713/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(297089/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(62669/200000)⟩,
    ⟨areaIndex (0,2,8),true,(195791/500000)⟩,
    ⟨areaIndex (1,3,9),false,(54521/100000)⟩,
    ⟨areaIndex (1,7,9),true,(6467/50000)⟩,
    ⟨areaIndex (1,2,9),true,(6467/50000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 20,[256,
    12,
    200],⟨areaIndex (0,7,8),true,(185989/500000)⟩⟩,
    .regular ⟨.polynomial 21,[245,
    18,
    230],⟨areaIndex (1,2,5),true,(312133/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[246,
    18,
    209],⟨areaIndex (1,5,7),true,(312133/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[247,
    29,
    12],⟨areaIndex (1,5,9),true,(148101/500000)⟩⟩,
    .regular ⟨.polynomial 33,[228,
    37,
    213],⟨areaIndex (2,4,8),true,(144467/500000)⟩⟩,
    .regular ⟨.polynomial 24,[229,
    16,
    39],⟨areaIndex (2,5,8),true,(362019/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[230,
    16,
    207],⟨areaIndex (2,6,8),true,(16641/50000)⟩⟩,
    .regular ⟨.polynomial 26,[220,
    223,
    41],⟨areaIndex (3,5,8),true,(151499/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,8),true,(151499/500000)⟩,
    ⟨areaIndex (2,6,8),true,(16641/50000)⟩,
    ⟨areaIndex (2,5,8),true,(362019/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(144467/500000)⟩,
    ⟨areaIndex (1,5,9),true,(148101/500000)⟩,
    ⟨areaIndex (1,5,7),true,(312133/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312133/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(185989/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 27,[42,
    16,
    208],⟨areaIndex (5,7,8),true,(351693/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    245,
    265,
    250,
    286],⟨areaIndex (5,8,9),true,(5851/50000)⟩⟩,
    .regular ⟨.polynomial 28,[23,
    231,
    11,
    24,
    208],⟨areaIndex (2,4,9),true,(103173/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[35,
    225,
    13,
    246,
    244],⟨areaIndex (0,3,7),true,(101431/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    225,
    268,
    233,
    220],⟨areaIndex (0,3,9),true,(111121/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[268,
    254,
    11,
    40,
    262],⟨areaIndex (1,2,8),true,(101941/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[258,
    8,
    255,
    243,
    267],⟨areaIndex (5,6,8),true,(134897/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[262,
    256,
    42,
    12,
    264],⟨areaIndex (1,7,8),true,(101941/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,7,8),true,(101941/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(134897/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(101941/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(111121/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(101431/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(103173/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(5851/50000)⟩,
    ⟨areaIndex (5,7,8),true,(351693/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 11,[257,
    230,
    0,
    8,
    221],⟨areaIndex (1,3,8),true,(1093/10000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    218,
    253,
    26,
    219],⟨areaIndex (1,6,9),true,(25703/250000)⟩⟩,
    .regular ⟨.polynomial 31,[40,
    232,
    253,
    10,
    251],⟨areaIndex (3,5,7),true,(107853/1000000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    286] ⟨areaIndex (0,2,3),true,(2098/15625)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    242] ⟨areaIndex (2,3,4),true,(1771/12500)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    238] ⟨areaIndex (2,3,5),true,(31099/200000)⟩,
    .support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    237] ⟨areaIndex (2,3,6),true,(77557/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[298,
    252,
    286,
    297,
    26,
    2,
    246],⟨areaIndex (3,4,6),true,(127403/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,6),true,(127403/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(77557/500000)⟩,
    ⟨areaIndex (2,3,5),true,(31099/200000)⟩,
    ⟨areaIndex (2,3,4),true,(1771/12500)⟩,
    ⟨areaIndex (0,2,3),true,(2098/15625)⟩,
    ⟨areaIndex (3,5,7),true,(107853/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(25703/250000)⟩,
    ⟨areaIndex (1,3,8),true,(1093/10000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[299,
    253,
    287,
    298,
    25,
    13,
    234],⟨areaIndex (4,6,9),true,(60879/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[207,
    34,
    283,
    288,
    305,
    23,
    32],⟨areaIndex (1,2,6),true,(126137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[208,
    35,
    284,
    289,
    304,
    23,
    32],⟨areaIndex (1,6,7),true,(126137/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[280,
    256,
    271,
    1,
    13,
    267],⟨areaIndex (1,6,8),false,(365601/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    229,
    264,
    10,
    283,
    5,
    262],⟨areaIndex (2,3,9),true,(1009/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[251,
    238,
    242,
    250,
    9,
    305,
    33],⟨areaIndex (0,2,9),true,(102993/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[252,
    239,
    243,
    251,
    18,
    295,
    29],⟨areaIndex (0,7,9),true,(186229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[253,
    240,
    244,
    252,
    9,
    263,
    25],⟨areaIndex (2,5,9),true,(76067/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,9),true,(76067/500000)⟩,
    ⟨areaIndex (0,7,9),true,(186229/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(102993/500000)⟩,
    ⟨areaIndex (2,3,9),true,(1009/10000)⟩,
    ⟨areaIndex (1,6,8),false,(365601/500000)⟩,
    ⟨areaIndex (1,6,7),true,(126137/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(126137/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(60879/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[254,
    241,
    245,
    253,
    9,
    263,
    25],⟨areaIndex (2,6,9),true,(73429/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[255,
    242,
    246,
    254,
    253,
    245,
    18],⟨areaIndex (5,6,9),true,(100473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[256,
    243,
    247,
    255,
    15,
    245,
    25],⟨areaIndex (5,7,9),true,(70897/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[252,
    25,
    248,
    251,
    290,
    33,
    21],⟨areaIndex (1,2,9),true,(25869/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[253,
    26,
    249,
    252,
    283,
    33,
    20],⟨areaIndex (1,7,9),true,(25869/200000)⟩⟩,
    .regular ⟨.polynomial 17,[293,
    7,
    261],⟨areaIndex (0,2,8),true,(195993/500000)⟩⟩,
    .regular ⟨.polynomial 18,[304,
    308,
    14],⟨areaIndex (0,3,4),true,(313403/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[295,
    26,
    252],⟨areaIndex (0,3,8),true,(297121/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,8),true,(297121/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(313403/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(195993/500000)⟩,
    ⟨areaIndex (1,7,9),true,(25869/200000)⟩,
    ⟨areaIndex (1,2,9),true,(25869/200000)⟩,
    ⟨areaIndex (5,7,9),true,(70897/500000)⟩,
    ⟨areaIndex (5,6,9),true,(100473/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(73429/500000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 32,[306,
    298,
    15],⟨areaIndex (0,4,9),true,(153879/500000)⟩⟩,
    .regular ⟨.polynomial 19,[304,
    300,
    26],⟨areaIndex (0,5,8),true,(320897/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[298,
    11,
    242],⟨areaIndex (0,7,8),true,(372229/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[287,
    17,
    272],⟨areaIndex (1,2,5),true,(312137/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[288,
    17,
    251],⟨areaIndex (1,5,7),true,(312137/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[289,
    27,
    11],⟨areaIndex (1,5,9),true,(59257/200000)⟩⟩,
    .regular ⟨.polynomial 33,[270,
    35,
    255],⟨areaIndex (2,4,8),true,(289173/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[271,
    15,
    37],⟨areaIndex (2,5,8),true,(181077/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,8),true,(181077/500000)⟩,
    ⟨areaIndex (2,4,8),true,(289173/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(59257/200000)⟩,
    ⟨areaIndex (1,5,7),true,(312137/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(312137/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(372229/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(320897/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(153879/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 25,[272,
    15,
    249],⟨areaIndex (2,6,8),true,(166429/500000)⟩⟩,
    .regular ⟨.polynomial 26,[262,
    265,
    39],⟨areaIndex (3,5,8),true,(15151/50000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    15,
    250],⟨areaIndex (5,7,8),true,(175907/500000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    287,
    307,
    292,
    328],⟨areaIndex (5,8,9),true,(58513/500000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    273,
    11,
    23,
    250],⟨areaIndex (2,4,9),true,(20653/200000)⟩⟩,
    .regular ⟨.polynomial 34,[33,
    267,
    13,
    288,
    286],⟨areaIndex (0,3,7),true,(101521/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    267,
    310,
    275,
    262],⟨areaIndex (0,3,9),true,(55567/500000)⟩⟩,
    .regular ⟨.polynomial 30,[310,
    296,
    11,
    38,
    304],⟨areaIndex (1,2,8),true,(50973/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,2,8),true,(50973/500000)⟩,
    ⟨areaIndex (0,3,9),true,(55567/500000)⟩,
    ⟨areaIndex (0,3,7),true,(101521/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(20653/200000)⟩,
    ⟨areaIndex (5,8,9),true,(58513/500000)⟩,
    ⟨areaIndex (5,7,8),true,(175907/500000)⟩,
    ⟨areaIndex (3,5,8),true,(15151/50000)⟩,
    ⟨areaIndex (2,6,8),true,(166429/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 8,[300,
    8,
    297,
    285,
    309],⟨areaIndex (5,6,8),true,(67457/500000)⟩⟩,
    .regular ⟨.polynomial 10,[304,
    298,
    40,
    12,
    306],⟨areaIndex (1,7,8),true,(50973/500000)⟩⟩,
    .regular ⟨.polynomial 11,[299,
    272,
    0,
    8,
    263],⟨areaIndex (1,3,8),true,(13663/125000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    260,
    295,
    25,
    261],⟨areaIndex (1,6,9),true,(25709/250000)⟩⟩,
    .regular ⟨.polynomial 31,[38,
    274,
    295,
    10,
    293],⟨areaIndex (3,5,7),true,(1686/15625)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    328] ⟨areaIndex (0,2,3),true,(13441/100000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    284] ⟨areaIndex (2,3,4),true,(70899/500000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    280] ⟨areaIndex (2,3,5),true,(155553/1000000)⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,5),true,(155553/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(70899/500000)⟩,
    ⟨areaIndex (0,2,3),true,(13441/100000)⟩,
    ⟨areaIndex (3,5,7),true,(1686/15625)⟩,
    ⟨areaIndex (1,6,9),true,(25709/250000)⟩,
    ⟨areaIndex (1,3,8),true,(13663/125000)⟩,
    ⟨areaIndex (1,7,8),true,(50973/500000)⟩,
    ⟨areaIndex (5,6,8),true,(67457/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [15,
    279] ⟨areaIndex (2,3,6),true,(38783/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[340,
    294,
    328,
    339,
    26,
    2,
    288],⟨areaIndex (3,4,6),true,(5097/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[341,
    295,
    329,
    340,
    25,
    13,
    276],⟨areaIndex (4,6,9),true,(7611/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,2,false⟩,[249,
    33,
    325,
    330,
    347,
    23,
    31],⟨areaIndex (1,2,6),true,(63069/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,5),6,1,7,false⟩,[250,
    34,
    326,
    331,
    346,
    23,
    31],⟨areaIndex (1,6,7),true,(63069/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[41,
    270,
    305,
    9,
    324,
    4,
    303],⟨areaIndex (2,3,9),true,(50451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[292,
    279,
    283,
    291,
    8,
    346,
    32],⟨areaIndex (0,2,9),true,(206147/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[293,
    280,
    284,
    292,
    17,
    336,
    28],⟨areaIndex (0,7,9),true,(46583/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,7,9),true,(46583/250000)⟩,
    ⟨areaIndex (0,2,9),true,(206147/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(50451/500000)⟩,
    ⟨areaIndex (1,6,7),true,(63069/500000)⟩,
    ⟨areaIndex (1,2,6),true,(63069/500000)⟩,
    ⟨areaIndex (4,6,9),true,(7611/62500)⟩,
    ⟨areaIndex (3,4,6),true,(5097/40000)⟩,
    ⟨areaIndex (2,3,6),true,(38783/250000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[294,
    281,
    285,
    293,
    8,
    304,
    24],⟨areaIndex (2,5,9),true,(152169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[295,
    282,
    286,
    294,
    8,
    304,
    24],⟨areaIndex (2,6,9),true,(36717/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[296,
    283,
    287,
    295,
    294,
    286,
    17],⟨areaIndex (5,6,9),true,(25119/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[297,
    284,
    288,
    296,
    14,
    286,
    24],⟨areaIndex (5,7,9),true,(5673/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[293,
    24,
    289,
    292,
    331,
    32,
    20],⟨areaIndex (1,2,9),true,(64673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[294,
    25,
    290,
    293,
    324,
    32,
    19],⟨areaIndex (1,7,9),true,(64673/500000)⟩⟩,
    .regular ⟨.polynomial 17,[334,
    7,
    302],⟨areaIndex (0,2,8),true,(392147/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[345,
    349,
    13],⟨areaIndex (0,3,4),true,(12537/40000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,4),true,(12537/40000)⟩,
    ⟨areaIndex (0,2,8),true,(392147/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(64673/500000)⟩,
    ⟨areaIndex (1,2,9),true,(64673/500000)⟩,
    ⟨areaIndex (5,7,9),true,(5673/40000)⟩,
    ⟨areaIndex (5,6,9),true,(25119/250000)⟩,
    ⟨areaIndex (2,6,9),true,(36717/250000)⟩,
    ⟨areaIndex (2,5,9),true,(152169/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 36,[336,
    25,
    293],⟨areaIndex (0,3,8),true,(148567/500000)⟩⟩,
    .regular ⟨.polynomial 32,[347,
    339,
    14],⟨areaIndex (0,4,9),true,(4809/15625)⟩⟩,
    .regular ⟨.polynomial 19,[345,
    341,
    25],⟨areaIndex (0,5,8),true,(160457/500000)⟩⟩,
    .regular ⟨.polynomial 20,[339,
    11,
    283],⟨areaIndex (0,7,8),true,(93083/250000)⟩⟩,
    .regular ⟨.polynomial 21,[328,
    16,
    313],⟨areaIndex (1,2,5),true,(156069/500000)⟩⟩,
    .regular ⟨.polynomial 22,[329,
    16,
    292],⟨areaIndex (1,5,7),true,(156069/500000)⟩⟩,
    .regular ⟨.polynomial 23,[330,
    26,
    11],⟨areaIndex (1,5,9),true,(37039/125000)⟩⟩,
    .regular ⟨.polynomial 33,[311,
    34,
    296],⟨areaIndex (2,4,8),true,(57853/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,4,8),true,(57853/200000)⟩,
    ⟨areaIndex (1,5,9),true,(37039/125000)⟩,
    ⟨areaIndex (1,5,7),true,(156069/500000)⟩,
    ⟨areaIndex (1,2,5),true,(156069/500000)⟩,
    ⟨areaIndex (0,7,8),true,(93083/250000)⟩,
    ⟨areaIndex (0,5,8),true,(160457/500000)⟩,
    ⟨areaIndex (0,4,9),true,(4809/15625)⟩,
    ⟨areaIndex (0,3,8),true,(148567/500000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 24,[312,
    15,
    36],⟨areaIndex (2,5,8),true,(72439/200000)⟩⟩,
    .regular ⟨.polynomial 25,[313,
    15,
    290],⟨areaIndex (2,6,8),true,(83217/250000)⟩⟩,
    .regular ⟨.polynomial 26,[303,
    306,
    38],⟨areaIndex (3,5,8),true,(151513/500000)⟩⟩,
    .regular ⟨.polynomial 27,[39,
    15,
    291],⟨areaIndex (5,7,8),true,(351851/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    328,
    348,
    333,
    369],⟨areaIndex (5,8,9),true,(29257/250000)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    314,
    11,
    23,
    291],⟨areaIndex (2,4,9),true,(103301/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[32,
    308,
    13,
    329,
    327],⟨areaIndex (0,3,7),true,(25389/250000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    308,
    351,
    316,
    303],⟨areaIndex (0,3,9),true,(111139/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,9),true,(111139/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(25389/250000)⟩,
    ⟨areaIndex (2,4,9),true,(103301/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(29257/250000)⟩,
    ⟨areaIndex (5,7,8),true,(351851/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(151513/500000)⟩,
    ⟨areaIndex (2,6,8),true,(83217/250000)⟩,
    ⟨areaIndex (2,5,8),true,(72439/200000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 30,[351,
    337,
    11,
    37,
    345],⟨areaIndex (1,2,8),true,(25487/250000)⟩⟩,
    .regular ⟨.polynomial 8,[341,
    8,
    338,
    326,
    350],⟨areaIndex (5,6,8),true,(3373/25000)⟩⟩,
    .regular ⟨.polynomial 10,[345,
    339,
    39,
    12,
    347],⟨areaIndex (1,7,8),true,(25487/250000)⟩⟩,
    .regular ⟨.polynomial 12,[12,
    300,
    335,
    24,
    301],⟨areaIndex (1,6,9),true,(25711/250000)⟩⟩,
    .regular ⟨.polynomial 31,[36,
    314,
    335,
    9,
    333],⟨areaIndex (3,5,7),true,(107919/1000000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [22,
    368] ⟨areaIndex (0,2,3),true,(26893/200000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    324] ⟨areaIndex (2,3,4),true,(141843/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [14,
    320] ⟨areaIndex (2,3,5),true,(155571/1000000)⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,5),true,(155571/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(141843/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(26893/200000)⟩,
    ⟨areaIndex (3,5,7),true,(107919/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(25711/250000)⟩,
    ⟨areaIndex (1,7,8),true,(25487/250000)⟩,
    ⟨areaIndex (5,6,8),true,(3373/25000)⟩,
    ⟨areaIndex (1,2,8),true,(25487/250000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [14,
    319] ⟨areaIndex (2,3,6),true,(155137/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[380,
    334,
    368,
    379,
    25,
    2,
    328],⟨areaIndex (3,4,6),true,(63717/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[381,
    335,
    369,
    380,
    24,
    12,
    316],⟨areaIndex (4,6,9),true,(121783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,1,8,true⟩,[360,
    336,
    351,
    39,
    10,
    347],⟨areaIndex (1,6,8),false,(731201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,6),9,2,3,false⟩,[0,
    309,
    344,
    8,
    363,
    3,
    342],⟨areaIndex (2,3,9),true,(100903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[331,
    318,
    322,
    330,
    7,
    385,
    30],⟨areaIndex (0,2,9),true,(206211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[332,
    319,
    323,
    331,
    15,
    375,
    26],⟨areaIndex (0,7,9),true,(186373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[333,
    320,
    324,
    332,
    7,
    343,
    22],⟨areaIndex (2,5,9),true,(152179/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,9),true,(152179/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(186373/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(206211/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(100903/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(731201/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(121783/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(63717/500000)⟩,
    ⟨areaIndex (2,3,6),true,(155137/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[334,
    321,
    325,
    333,
    7,
    343,
    22],⟨areaIndex (2,6,9),true,(146871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[335,
    322,
    326,
    334,
    333,
    325,
    15],⟨areaIndex (5,6,9),true,(100477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[336,
    323,
    327,
    335,
    13,
    325,
    22],⟨areaIndex (5,7,9),true,(70917/500000)⟩⟩,
    .regular ⟨.polynomial 17,[371,
    5,
    339],⟨areaIndex (0,2,8),true,(392211/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[382,
    386,
    10],⟨areaIndex (0,3,4),true,(156717/500000)⟩⟩,
    .regular ⟨.polynomial 36,[373,
    21,
    330],⟨areaIndex (0,3,8),true,(297139/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[384,
    376,
    11],⟨areaIndex (0,4,9),true,(307783/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[382,
    378,
    21],⟨areaIndex (0,5,8),true,(8023/25000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,8),true,(8023/25000)⟩,
    ⟨areaIndex (0,4,9),true,(307783/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(297139/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(156717/500000)⟩,
    ⟨areaIndex (0,2,8),true,(392211/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(70917/500000)⟩,
    ⟨areaIndex (5,6,9),true,(100477/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(146871/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 37,[383,
    378,
    6],⟨areaIndex (0,5,9),true,(286477/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[377,
    10,
    321],⟨areaIndex (0,7,8),true,(372373/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[366,
    22,
    8],⟨areaIndex (1,5,9),true,(296321/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[347,
    29,
    332],⟨areaIndex (2,4,8),true,(289301/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[348,
    12,
    31],⟨areaIndex (2,5,8),true,(362207/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[349,
    12,
    326],⟨areaIndex (2,6,8),true,(332871/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[339,
    342,
    33],⟨areaIndex (3,5,8),true,(75757/250000)⟩⟩,
    .regular ⟨.polynomial 27,[34,
    12,
    327],⟨areaIndex (5,7,8),true,(175931/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,7,8),true,(175931/500000)⟩,
    ⟨areaIndex (3,5,8),true,(75757/250000)⟩,
    ⟨areaIndex (2,6,8),true,(332871/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(362207/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(289301/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(296321/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(372373/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(286477/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 6,[8,
    364,
    384,
    369,
    405],⟨areaIndex (5,8,9),true,(117029/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    350,
    10,
    20,
    327],⟨areaIndex (2,4,9),true,(20663/200000)⟩⟩,
    .regular ⟨.polynomial 34,[28,
    344,
    12,
    365,
    363],⟨areaIndex (0,3,7),true,(101571/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[12,
    344,
    387,
    352,
    339],⟨areaIndex (0,3,9),true,(111141/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[373,
    346,
    33,
    5,
    337],⟨areaIndex (1,3,8),true,(54653/500000)⟩⟩,
    .regular ⟨.polynomial 12,[10,
    334,
    369,
    19,
    335],⟨areaIndex (1,6,9),true,(51423/500000)⟩⟩,
    .regular ⟨.polynomial 31,[30,
    348,
    369,
    7,
    367],⟨areaIndex (3,5,7),true,(107923/1000000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [19,
    402] ⟨areaIndex (0,2,3),true,(134487/1000000)⟩]
def state41 : List Endpoint := [⟨areaIndex (0,2,3),true,(134487/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(107923/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(51423/500000)⟩,
    ⟨areaIndex (1,3,8),true,(54653/500000)⟩,
    ⟨areaIndex (0,3,9),true,(111141/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(101571/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(20663/200000)⟩,
    ⟨areaIndex (5,8,9),true,(117029/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [12,
    358] ⟨areaIndex (2,3,4),true,(7093/50000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    354] ⟨areaIndex (2,3,5),true,(19447/125000)⟩,
    .support 16 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [12,
    353] ⟨areaIndex (2,3,6),true,(77569/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[414,
    368,
    402,
    413,
    22,
    2,
    362],⟨areaIndex (3,4,6),true,(127437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[415,
    369,
    403,
    414,
    21,
    10,
    350],⟨areaIndex (4,6,9),true,(24357/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[363,
    350,
    354,
    362,
    5,
    417,
    25],⟨areaIndex (0,2,9),true,(206237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[364,
    351,
    355,
    363,
    11,
    407,
    20],⟨areaIndex (0,7,9),true,(18639/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[365,
    352,
    356,
    364,
    5,
    375,
    18],⟨areaIndex (2,5,9),true,(76091/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,5,9),true,(76091/500000)⟩,
    ⟨areaIndex (0,7,9),true,(18639/100000)⟩,
    ⟨areaIndex (0,2,9),true,(206237/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(24357/200000)⟩,
    ⟨areaIndex (3,4,6),true,(127437/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(77569/500000)⟩,
    ⟨areaIndex (2,3,5),true,(19447/125000)⟩,
    ⟨areaIndex (2,3,4),true,(7093/50000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[366,
    353,
    357,
    365,
    9,
    355,
    16],⟨areaIndex (5,7,9),true,(141837/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[401,
    3,
    369],⟨areaIndex (0,2,8),true,(392237/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[412,
    416,
    6],⟨areaIndex (0,3,4),true,(313437/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[403,
    15,
    360],⟨areaIndex (0,3,8),true,(297141/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[414,
    406,
    7],⟨areaIndex (0,4,9),true,(61557/200000)⟩⟩,
    .regular ⟨.polynomial 20,[405,
    6,
    349],⟨areaIndex (0,7,8),true,(37239/100000)⟩⟩,
    .regular ⟨.polynomial 23,[394,
    16,
    36],⟨areaIndex (1,5,9),true,(296323/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[375,
    21,
    360],⟨areaIndex (2,4,8),true,(57863/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,4,8),true,(57863/200000)⟩,
    ⟨areaIndex (1,5,9),true,(296323/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(37239/100000)⟩,
    ⟨areaIndex (0,4,9),true,(61557/200000)⟩,
    ⟨areaIndex (0,3,8),true,(297141/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(313437/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(392237/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(141837/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 24,[376,
    8,
    23],⟨areaIndex (2,5,8),true,(362211/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[366,
    369,
    24],⟨areaIndex (3,5,8),true,(303029/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[25,
    9,
    354],⟨areaIndex (5,7,8),true,(175933/500000)⟩⟩,
    .regular ⟨.polynomial 7,[34,
    391,
    411,
    4,
    357],⟨areaIndex (0,1,9),true,(151057/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[14,
    377,
    7,
    47,
    354],⟨areaIndex (2,4,9),true,(103321/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[21,
    371,
    9,
    392,
    390],⟨areaIndex (0,3,7),true,(12697/125000)⟩⟩,
    .regular ⟨.polynomial 8,[402,
    5,
    399,
    387,
    411],⟨areaIndex (5,6,8),true,(67461/500000)⟩⟩,
    .regular ⟨.polynomial 12,[8,
    360,
    395,
    45,
    361],⟨areaIndex (1,6,9),true,(102847/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (1,6,9),true,(102847/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(67461/500000)⟩,
    ⟨areaIndex (0,3,7),true,(12697/125000)⟩,
    ⟨areaIndex (2,4,9),true,(103321/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(151057/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(175933/500000)⟩,
    ⟨areaIndex (3,5,8),true,(303029/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(362211/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 31,[22,
    374,
    395,
    6,
    393],⟨areaIndex (3,5,7),true,(4317/40000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [15,
    428] ⟨areaIndex (0,2,3),true,(4203/31250)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    384] ⟨areaIndex (2,3,4),true,(141867/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [10,
    380] ⟨areaIndex (2,3,5),true,(77789/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[439,
    393,
    427,
    438,
    17,
    1,
    387],⟨areaIndex (3,4,6),true,(63719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[440,
    394,
    428,
    439,
    16,
    8,
    375],⟨areaIndex (4,6,9),true,(60893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[388,
    375,
    379,
    387,
    4,
    442,
    20],⟨areaIndex (0,2,9),true,(206247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[389,
    376,
    380,
    388,
    9,
    432,
    17],⟨areaIndex (0,7,9),true,(46599/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,7,9),true,(46599/250000)⟩,
    ⟨areaIndex (0,2,9),true,(206247/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(60893/500000)⟩,
    ⟨areaIndex (3,4,6),true,(63719/500000)⟩,
    ⟨areaIndex (2,3,5),true,(77789/500000)⟩,
    ⟨areaIndex (2,3,4),true,(141867/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(4203/31250)⟩,
    ⟨areaIndex (3,5,7),true,(4317/40000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[390,
    377,
    381,
    389,
    4,
    400,
    15],⟨areaIndex (2,5,9),true,(152183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[391,
    378,
    382,
    390,
    8,
    380,
    14],⟨areaIndex (5,7,9),true,(70919/500000)⟩⟩,
    .regular ⟨.polynomial 17,[426,
    3,
    394],⟨areaIndex (0,2,8),true,(392247/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[437,
    441,
    6],⟨areaIndex (0,3,4),true,(156719/500000)⟩⟩,
    .regular ⟨.polynomial 32,[438,
    430,
    6],⟨areaIndex (0,4,9),true,(153893/500000)⟩⟩,
    .regular ⟨.polynomial 19,[436,
    432,
    14],⟨areaIndex (0,5,8),true,(160461/500000)⟩⟩,
    .regular ⟨.polynomial 20,[430,
    6,
    374],⟨areaIndex (0,7,8),true,(93099/250000)⟩⟩,
    .regular ⟨.polynomial 33,[399,
    18,
    384],⟨areaIndex (2,4,8),true,(289321/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,8),true,(289321/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(93099/250000)⟩,
    ⟨areaIndex (0,5,8),true,(160461/500000)⟩,
    ⟨areaIndex (0,4,9),true,(153893/500000)⟩,
    ⟨areaIndex (0,3,4),true,(156719/500000)⟩,
    ⟨areaIndex (0,2,8),true,(392247/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(70919/500000)⟩,
    ⟨areaIndex (2,5,9),true,(152183/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 24,[400,
    7,
    47],⟨areaIndex (2,5,8),true,(90553/250000)⟩⟩,
    .regular ⟨.polynomial 28,[10,
    398,
    4,
    68,
    375],⟨areaIndex (2,4,9),true,(103323/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[16,
    392,
    30,
    413,
    411],⟨areaIndex (0,3,7),true,(50789/500000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [8,
    446] ⟨areaIndex (0,2,3),true,(269/2000)⟩,
    .support 14 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    402] ⟨areaIndex (2,3,4),true,(14187/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[456,
    410,
    444,
    455,
    9,
    0,
    404],⟨areaIndex (3,4,6),true,(127439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[457,
    411,
    445,
    456,
    9,
    4,
    392],⟨areaIndex (4,6,9),true,(121787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[405,
    392,
    396,
    404,
    3,
    459,
    12],⟨areaIndex (0,2,9),true,(51563/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,9),true,(51563/250000)⟩,
    ⟨areaIndex (4,6,9),true,(121787/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(127439/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(14187/100000)⟩,
    ⟨areaIndex (0,2,3),true,(269/2000)⟩,
    ⟨areaIndex (0,3,7),true,(50789/500000)⟩,
    ⟨areaIndex (2,4,9),true,(103323/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(90553/250000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[406,
    393,
    397,
    405,
    5,
    449,
    9],⟨areaIndex (0,7,9),true,(186399/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[407,
    394,
    398,
    406,
    21,
    417,
    8],⟨areaIndex (2,5,9),true,(19023/125000)⟩⟩,
    .regular ⟨.polynomial 17,[442,
    2,
    410],⟨areaIndex (0,2,8),true,(98063/250000)⟩⟩,
    .regular ⟨.polynomial 18,[453,
    457,
    5],⟨areaIndex (0,3,4),true,(313439/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[454,
    446,
    5],⟨areaIndex (0,4,9),true,(307787/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[445,
    4,
    389],⟨areaIndex (0,7,8),true,(372399/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[414,
    4,
    61],⟨areaIndex (2,5,8),true,(362213/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[11,
    405,
    43,
    426,
    424],⟨areaIndex (0,3,7),true,(101579/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,7),true,(101579/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(362213/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(372399/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(307787/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(313439/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(98063/250000)⟩,
    ⟨areaIndex (2,5,9),true,(19023/125000)⟩,
    ⟨areaIndex (0,7,9),true,(186399/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 35,[3,
    405,
    448,
    413,
    400],⟨areaIndex (0,3,9),true,(55571/500000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [6,
    460] ⟨areaIndex (0,2,3),true,(134501/1000000)⟩,
    .support 15 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    411] ⟨areaIndex (2,3,5),true,(155579/1000000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[417,
    404,
    408,
    416,
    1,
    471,
    8],⟨areaIndex (0,2,9),true,(206253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[418,
    405,
    409,
    417,
    4,
    461,
    6],⟨areaIndex (0,7,9),true,(233/1250)⟩⟩,
    .regular ⟨.polynomial 17,[453,
    1,
    421],⟨areaIndex (0,2,8),true,(392253/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[454,
    5,
    411],⟨areaIndex (0,3,8),true,(148571/500000)⟩⟩,
    .regular ⟨.polynomial 20,[455,
    2,
    399],⟨areaIndex (0,7,8),true,(931/2500)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,7,8),true,(931/2500)⟩,
    ⟨areaIndex (0,3,8),true,(148571/500000)⟩,
    ⟨areaIndex (0,2,8),true,(392253/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(233/1250)⟩,
    ⟨areaIndex (0,2,9),true,(206253/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(155579/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(134501/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(55571/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 34,[6,
    414,
    1,
    435,
    433],⟨areaIndex (0,3,7),true,(5079/50000)⟩⟩,
    .support 13 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [3,
    468] ⟨areaIndex (0,2,3),true,(67251/500000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[424,
    411,
    415,
    423,
    0,
    478,
    4],⟨areaIndex (0,2,9),true,(103127/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[425,
    412,
    416,
    424,
    2,
    468,
    3],⟨areaIndex (0,7,9),true,(186401/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[460,
    1,
    428],⟨areaIndex (0,2,8),true,(196127/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,2,8),true,(196127/500000)⟩,
    ⟨areaIndex (0,7,9),true,(186401/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(103127/500000)⟩,
    ⟨areaIndex (0,2,3),true,(67251/500000)⟩,
    ⟨areaIndex (0,3,7),true,(5079/50000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def bounds : List Endpoint := state50

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage65Coordinates.final_holds S ht hg
  have hs := Context23.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed80 S ht hg hbox hs,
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
  exact h51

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

theorem bound240 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,9),false,(486217/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound707 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,9),false,(54521/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound879 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,9),true,(64673/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound880 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,7,9),true,(64673/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound896 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,5),true,(156069/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound898 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,5,7),true,(156069/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound958 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,6,9),true,(100477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound981 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,6,8),true,(332871/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound997 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,8),true,(54653/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1007 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,3,6),true,(77569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1045 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,1,9),true,(151057/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1050 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,6,9),true,(102847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1075 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (5,7,9),true,(70919/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1082 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,8),true,(160461/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1101 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,9),true,(121787/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,5,9),true,(19023/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1112 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,4),true,(313439/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,9),true,(307787/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1121 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,9),true,(55571/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (2,3,5),true,(155579/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1135 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,3),true,(67251/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1137 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,9),true,(103127/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1138 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,7,9),true,(186401/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1139 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,8),true,(196127/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage65Areas
