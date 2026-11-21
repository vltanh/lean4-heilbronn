module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage38Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage40Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 40 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage40Areas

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
local notation "facts" => Context15.facts

theorem previous38 (hg : AllHold (SFact.Holds W) Context15.given) :
    AllHold (SFact.Holds W) Context13.given := by
  have hn : Context13.given.all (Context15.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(21081/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound16 S ht (previous38 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound32 S ht (previous38 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(13321/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound38 S ht (previous38 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(320724950411/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (320724950411/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(12419/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound40 S ht (previous38 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound52 S ht (previous38 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(28293/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound58 S ht (previous38 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(20603/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound66 S ht (previous38 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(153897/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound68 S ht (previous38 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound74 S ht (previous38 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound76 S ht (previous38 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound78 S ht (previous38 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound82 S ht (previous38 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound84 S ht (previous38 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound85 S ht (previous38 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound86 S ht (previous38 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound94 S ht (previous38 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound102 S ht (previous38 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound106 S ht (previous38 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound107 S ht (previous38 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound110 S ht (previous38 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound116 S ht (previous38 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound120 S ht (previous38 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound122 S ht (previous38 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound124 S ht (previous38 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound125 S ht (previous38 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound126 S ht (previous38 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(2439/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound130 S ht (previous38 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(175389861377/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (175389861377/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound141 S ht (previous38 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound147 S ht (previous38 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (2,5,8))).2

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(20657/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound154 S ht (previous38 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound171 S ht (previous38 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound172 S ht (previous38 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound189 S ht (previous38 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound205 S ht (previous38 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound206 S ht (previous38 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(290661/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound208 S ht (previous38 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound211 S ht (previous38 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound217 S ht (previous38 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound221 S ht (previous38 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(47789/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound222 S ht (previous38 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(6461/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound226 S ht (previous38 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage38Areas.bound229 S ht (previous38 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage40Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(2423/4000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(6461/62500)⟩,
    ⟨areaIndex (5,6,9),true,(47789/500000)⟩,
    ⟨areaIndex (5,6,8),false,(351923/500000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),false,(458581/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(290661/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(289197/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(9109/20000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,7),true,(689/6250)⟩,
    ⟨areaIndex (3,4,6),false,(556937/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(20657/200000)⟩,
    ⟨areaIndex (2,5,8),false,(1)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),false,(311079/500000)⟩,
    ⟨areaIndex (2,4,6),false,(98149/200000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(175389861377/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(2439/25000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(276133/500000)⟩,
    ⟨areaIndex (1,8,9),true,(56691/500000)⟩,
    ⟨areaIndex (1,7,9),true,(75491/500000)⟩,
    ⟨areaIndex (1,7,8),true,(119497/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,7),true,(61199/200000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(2878/15625)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(125493/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,3,4),true,(10617/31250)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(141847/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(28641/250000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,4),true,(151057/500000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(153897/500000)⟩,
    ⟨areaIndex (0,7,8),true,(20603/62500)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(28293/200000)⟩,
    ⟨areaIndex (0,5,8),false,(21803/25000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(12419/40000)⟩,
    ⟨areaIndex (0,3,8),false,(320724950411/500000000000)⟩,
    ⟨areaIndex (0,3,8),true,(13321/40000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(21803/25000)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,2,3),true,(21081/200000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,5,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (2,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .fan (3,5,8) 9
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (5,6,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .fan (5,7,8) 9
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def terms6 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause6 : Clause := [(terms6.index facts).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms7 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation8 : Relation := .affine (0,3,5,6)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,3,6,8)
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,5,8,9)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,6,7,8)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (2,5,8,9)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (5,6,8,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (5,7,8,9)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,6,7,9)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (4,6,8,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def terms19 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .affine (0,2,6,8)
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,3,6,9)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def terms22 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause22 : Clause := [(terms22.index facts).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .affine (1,3,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def terms24 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause24 : Clause := [(terms24.index facts).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation25 : Relation := .affine (0,4,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,2,5,6)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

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
    clause26]

def steps0 : List Step := [.regular ⟨.polynomial 0,[74,
    3,
    68],⟨areaIndex (0,5,8),true,(65493/200000)⟩⟩,
    .regular ⟨.polynomial 0,[76,
    4,
    69],⟨areaIndex (0,5,9),false,(17153/25000)⟩⟩,
    .regular ⟨.polynomial 1,[31,
    5,
    28],⟨areaIndex (2,5,8),true,(57857/200000)⟩⟩,
    .regular ⟨.polynomial 2,[23,
    6,
    20],⟨areaIndex (3,5,9),false,(397597/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[9,
    5,
    7],⟨areaIndex (5,6,8),true,(140789/500000)⟩⟩,
    .regular ⟨.polynomial 4,[9,
    5,
    8],⟨areaIndex (5,7,8),true,(9043/31250)⟩⟩,
    .regular ⟨.polynomial 5,[46,
    24,
    44,
    27,
    42],⟨areaIndex (3,5,7),true,(789/8000)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [2,
    27] ⟨areaIndex (3,5,6),true,(7559/62500)⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,6),true,(7559/62500)⟩,
    ⟨areaIndex (3,5,7),true,(789/8000)⟩,
    ⟨areaIndex (5,7,8),true,(9043/31250)⟩,
    ⟨areaIndex (5,6,8),true,(140789/500000)⟩,
    ⟨areaIndex (3,5,9),false,(397597/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(57857/200000)⟩,
    ⟨areaIndex (0,5,9),false,(17153/25000)⟩,
    ⟨areaIndex (0,5,8),true,(65493/200000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    28] ⟨areaIndex (2,3,5),true,(62127/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,8,false⟩,[97,
    40,
    85,
    96,
    92,
    46,
    30],⟨areaIndex (3,6,8),true,(3687/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[98,
    41,
    86,
    97,
    80,
    38,
    4],⟨areaIndex (6,7,8),true,(1187/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,3,5,true⟩,[93,
    1,
    83,
    95,
    96,
    32],⟨areaIndex (3,5,6),false,(578783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,5,false⟩,[87,
    15,
    80,
    86,
    102,
    60],⟨areaIndex (1,5,9),false,(77681/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[36,
    21,
    30,
    35,
    99,
    93,
    12],⟨areaIndex (0,5,9),true,(86433/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[37,
    22,
    31,
    36,
    5,
    49,
    11],⟨areaIndex (2,5,9),true,(133587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[38,
    23,
    32,
    37,
    7,
    31,
    10],⟨areaIndex (5,6,9),true,(65811/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,9),true,(65811/500000)⟩,
    ⟨areaIndex (2,5,9),true,(133587/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(86433/500000)⟩,
    ⟨areaIndex (1,5,9),false,(77681/100000)⟩,
    ⟨areaIndex (3,5,6),false,(578783/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(1187/8000)⟩,
    ⟨areaIndex (3,6,8),true,(3687/25000)⟩,
    ⟨areaIndex (2,3,5),true,(62127/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[39,
    24,
    33,
    38,
    9,
    31,
    10],⟨areaIndex (5,7,9),true,(16129/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,8,false⟩,[40,
    25,
    34,
    39,
    37,
    31],⟨areaIndex (5,8,9),false,(358807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,5,false⟩,[24,
    19,
    21,
    2,
    49,
    48],⟨areaIndex (2,5,9),false,(14469/20000)⟩⟩,
    .regular ⟨.polynomial 8,[95,
    103,
    11],⟨areaIndex (0,3,5),true,(334217/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[104,
    92,
    10],⟨areaIndex (0,3,8),true,(8337/25000)⟩⟩,
    .regular ⟨.polynomial 10,[89,
    7,
    24],⟨areaIndex (0,5,8),true,(179433/500000)⟩⟩,
    .regular ⟨.polynomial 11,[95,
    94,
    11],⟨areaIndex (0,7,8),true,(107/320)⟩⟩,
    .regular ⟨.polynomial 12,[49,
    8,
    26],⟨areaIndex (2,5,8),true,(319587/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,8),true,(319587/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(107/320)⟩,
    ⟨areaIndex (0,5,8),true,(179433/500000)⟩,
    ⟨areaIndex (0,3,8),true,(8337/25000)⟩,
    ⟨areaIndex (0,3,5),true,(334217/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(14469/20000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(16129/125000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 13,[27,
    8,
    25],⟨areaIndex (5,6,8),true,(158811/500000)⟩⟩,
    .regular ⟨.polynomial 14,[28,
    8,
    25],⟨areaIndex (5,7,8),true,(39379/125000)⟩⟩,
    .regular ⟨.polynomial 15,[115,
    44,
    5,
    64,
    62],⟨areaIndex (0,3,7),true,(58179/500000)⟩⟩,
    .regular ⟨.polynomial 16,[108,
    40,
    13,
    49,
    23],⟨areaIndex (0,4,9),true,(22611/200000)⟩⟩,
    .regular ⟨.polynomial 5,[19,
    46,
    66,
    49,
    64],⟨areaIndex (3,5,7),true,(3341/31250)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [4,
    49] ⟨areaIndex (3,5,6),true,(68213/500000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [6,
    50] ⟨areaIndex (2,3,5),true,(13727/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,8,false⟩,[119,
    62,
    107,
    118,
    10,
    68,
    52],⟨areaIndex (3,6,8),true,(73769/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,6,8),true,(73769/500000)⟩,
    ⟨areaIndex (2,3,5),true,(13727/100000)⟩,
    ⟨areaIndex (3,5,6),true,(68213/500000)⟩,
    ⟨areaIndex (3,5,7),true,(3341/31250)⟩,
    ⟨areaIndex (0,4,9),true,(22611/200000)⟩,
    ⟨areaIndex (0,3,7),true,(58179/500000)⟩,
    ⟨areaIndex (5,7,8),true,(39379/125000)⟩,
    ⟨areaIndex (5,6,8),true,(158811/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[120,
    63,
    108,
    119,
    9,
    60,
    6],⟨areaIndex (6,7,8),true,(7613/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[121,
    64,
    109,
    120,
    102,
    60,
    16],⟨areaIndex (6,7,9),true,(5003/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[111,
    42,
    102,
    6,
    7,
    58,
    52],⟨areaIndex (3,7,9),true,(12209/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[95,
    5,
    86,
    94,
    88,
    57,
    48],⟨areaIndex (4,6,9),true,(105869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[90,
    46,
    82,
    92,
    126,
    116,
    14],⟨areaIndex (0,5,6),true,(30169/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[60,
    45,
    54,
    59,
    17,
    117,
    15],⟨areaIndex (0,5,9),true,(45863/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[61,
    46,
    55,
    60,
    7,
    73,
    14],⟨areaIndex (2,5,9),true,(70657/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[62,
    47,
    56,
    61,
    9,
    55,
    14],⟨areaIndex (5,6,9),true,(140813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,9),true,(140813/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(70657/500000)⟩,
    ⟨areaIndex (0,5,9),true,(45863/250000)⟩,
    ⟨areaIndex (0,5,6),true,(30169/250000)⟩,
    ⟨areaIndex (4,6,9),true,(105869/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(12209/125000)⟩,
    ⟨areaIndex (6,7,9),true,(5003/40000)⟩,
    ⟨areaIndex (6,7,8),true,(7613/50000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[63,
    48,
    57,
    62,
    11,
    55,
    14],⟨areaIndex (5,7,9),true,(135087/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    125,
    11],⟨areaIndex (0,3,5),true,(175051/500000)⟩⟩,
    .regular ⟨.polynomial 9,[126,
    114,
    10],⟨areaIndex (0,3,8),true,(166769/500000)⟩⟩,
    .regular ⟨.polynomial 10,[111,
    5,
    46],⟨areaIndex (0,5,8),true,(92363/250000)⟩⟩,
    .regular ⟨.polynomial 11,[117,
    116,
    11],⟨areaIndex (0,7,8),true,(16913/50000)⟩⟩,
    .regular ⟨.polynomial 17,[118,
    116,
    11],⟨areaIndex (0,7,9),true,(12443/40000)⟩⟩,
    .regular ⟨.polynomial 12,[72,
    7,
    49],⟨areaIndex (2,5,8),true,(163657/500000)⟩⟩,
    .regular ⟨.polynomial 18,[55,
    11,
    48],⟨areaIndex (4,6,8),true,(291869/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,6,8),true,(291869/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(163657/500000)⟩,
    ⟨areaIndex (0,7,9),true,(12443/40000)⟩,
    ⟨areaIndex (0,7,8),true,(16913/50000)⟩,
    ⟨areaIndex (0,5,8),true,(92363/250000)⟩,
    ⟨areaIndex (0,3,8),true,(166769/500000)⟩,
    ⟨areaIndex (0,3,5),true,(175051/500000)⟩,
    ⟨areaIndex (5,7,9),true,(135087/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 13,[51,
    8,
    49],⟨areaIndex (5,6,8),true,(326813/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[52,
    8,
    49],⟨areaIndex (5,7,8),true,(321087/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[139,
    68,
    7,
    88,
    86],⟨areaIndex (0,3,7),true,(58187/500000)⟩⟩,
    .regular ⟨.polynomial 16,[132,
    64,
    13,
    73,
    47],⟨areaIndex (0,4,9),true,(28883/250000)⟩⟩,
    .regular ⟨.polynomial 5,[21,
    70,
    90,
    73,
    88],⟨areaIndex (3,5,7),true,(110363/1000000)⟩⟩,
    .support 19 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [21,
    89] ⟨areaIndex (2,6,8),true,(24237/250000)⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [5,
    74] ⟨areaIndex (3,5,6),true,(70187/500000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [8,
    75] ⟨areaIndex (2,3,5),true,(140589/1000000)⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,5),true,(140589/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(70187/500000)⟩,
    ⟨areaIndex (2,6,8),true,(24237/250000)⟩,
    ⟨areaIndex (3,5,7),true,(110363/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(28883/250000)⟩,
    ⟨areaIndex (0,3,7),true,(58187/500000)⟩,
    ⟨areaIndex (5,7,8),true,(321087/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(326813/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,8,false⟩,[144,
    87,
    19,
    143,
    13,
    93,
    77],⟨areaIndex (3,6,8),true,(73773/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[145,
    88,
    20,
    144,
    12,
    85,
    7],⟨areaIndex (6,7,8),true,(38383/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[146,
    89,
    21,
    145,
    12,
    85,
    17],⟨areaIndex (6,7,9),true,(126269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[137,
    70,
    132,
    138,
    140,
    81,
    24],⟨areaIndex (3,6,9),true,(31119/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[137,
    68,
    128,
    8,
    9,
    84,
    78],⟨areaIndex (3,7,9),true,(48837/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[121,
    6,
    112,
    120,
    114,
    83,
    74],⟨areaIndex (4,6,9),true,(106241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[116,
    14,
    108,
    118,
    152,
    142,
    18],⟨areaIndex (0,5,6),true,(60889/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[86,
    71,
    80,
    85,
    21,
    143,
    19],⟨areaIndex (0,5,9),true,(94087/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,9),true,(94087/500000)⟩,
    ⟨areaIndex (0,5,6),true,(60889/500000)⟩,
    ⟨areaIndex (4,6,9),true,(106241/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(48837/500000)⟩,
    ⟨areaIndex (3,6,9),true,(31119/250000)⟩,
    ⟨areaIndex (6,7,9),true,(126269/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(38383/250000)⟩,
    ⟨areaIndex (3,6,8),true,(73773/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[87,
    72,
    81,
    86,
    8,
    99,
    17],⟨areaIndex (2,5,9),true,(28657/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[88,
    73,
    82,
    87,
    10,
    81,
    16],⟨areaIndex (5,6,9),true,(143157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[89,
    74,
    83,
    88,
    13,
    81,
    16],⟨areaIndex (5,7,9),true,(68391/500000)⟩⟩,
    .regular ⟨.polynomial 20,[154,
    139,
    13],⟨areaIndex (0,2,8),true,(70737/250000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    152,
    13],⟨areaIndex (0,3,5),true,(22197/62500)⟩⟩,
    .regular ⟨.polynomial 9,[153,
    141,
    12],⟨areaIndex (0,3,8),true,(166773/500000)⟩⟩,
    .regular ⟨.polynomial 21,[154,
    141,
    10],⟨areaIndex (0,3,9),true,(77619/250000)⟩⟩,
    .regular ⟨.polynomial 10,[139,
    7,
    74],⟨areaIndex (0,5,8),true,(187087/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,8),true,(187087/500000)⟩,
    ⟨areaIndex (0,3,9),true,(77619/250000)⟩,
    ⟨areaIndex (0,3,8),true,(166773/500000)⟩,
    ⟨areaIndex (0,3,5),true,(22197/62500)⟩,
    ⟨areaIndex (0,2,8),true,(70737/250000)⟩,
    ⟨areaIndex (5,7,9),true,(68391/500000)⟩,
    ⟨areaIndex (5,6,9),true,(143157/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(28657/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 11,[145,
    144,
    14],⟨areaIndex (0,7,8),true,(84883/250000)⟩⟩,
    .regular ⟨.polynomial 17,[146,
    144,
    14],⟨areaIndex (0,7,9),true,(312269/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[100,
    9,
    77],⟨areaIndex (2,5,8),true,(65857/200000)⟩⟩,
    .regular ⟨.polynomial 18,[83,
    13,
    76],⟨areaIndex (4,6,8),true,(292241/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[79,
    10,
    77],⟨areaIndex (5,6,8),true,(329157/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[80,
    10,
    77],⟨areaIndex (5,7,8),true,(161391/500000)⟩⟩,
    .regular ⟨.polynomial 5,[22,
    96,
    116,
    99,
    114],⟨areaIndex (3,5,7),true,(55621/500000)⟩⟩,
    .support 22 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [11,
    161] ⟨areaIndex (0,2,3),true,(105531/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,3),true,(105531/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(55621/500000)⟩,
    ⟨areaIndex (5,7,8),true,(161391/500000)⟩,
    ⟨areaIndex (5,6,8),true,(329157/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292241/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(65857/200000)⟩,
    ⟨areaIndex (0,7,9),true,(312269/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(84883/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 19 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [23,
    116] ⟨areaIndex (2,6,8),true,(96953/1000000)⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [4,
    101] ⟨areaIndex (3,5,6),true,(7069/50000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [7,
    102] ⟨areaIndex (2,3,5),true,(28287/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,8,false⟩,[171,
    114,
    20,
    170,
    13,
    120,
    104],⟨areaIndex (3,6,8),true,(147547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[172,
    115,
    21,
    171,
    11,
    112,
    6],⟨areaIndex (6,7,8),true,(153911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[173,
    116,
    22,
    172,
    11,
    112,
    18],⟨areaIndex (6,7,9),true,(126639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[164,
    97,
    159,
    165,
    15,
    108,
    25],⟨areaIndex (3,6,9),true,(124477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[147,
    5,
    138,
    146,
    140,
    109,
    100],⟨areaIndex (4,6,9),true,(3323/31250)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,6,9),true,(3323/31250)⟩,
    ⟨areaIndex (3,6,9),true,(124477/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(126639/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(153911/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(147547/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(28287/200000)⟩,
    ⟨areaIndex (3,5,6),true,(7069/50000)⟩,
    ⟨areaIndex (2,6,8),true,(96953/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[142,
    12,
    134,
    144,
    178,
    168,
    16],⟨areaIndex (0,5,6),true,(12227/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[112,
    97,
    106,
    111,
    20,
    169,
    17],⟨areaIndex (0,5,9),true,(189917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[113,
    98,
    107,
    112,
    7,
    125,
    15],⟨areaIndex (2,5,9),true,(143787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[114,
    99,
    108,
    113,
    130,
    125,
    10],⟨areaIndex (2,6,9),true,(47259/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[115,
    100,
    109,
    114,
    10,
    108,
    15],⟨areaIndex (5,6,9),true,(28751/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[116,
    101,
    110,
    115,
    14,
    108,
    15],⟨areaIndex (5,7,9),true,(68621/500000)⟩⟩,
    .regular ⟨.polynomial 8,[5,
    178,
    12],⟨areaIndex (0,3,5),true,(7133/20000)⟩⟩,
    .regular ⟨.polynomial 9,[179,
    167,
    11],⟨areaIndex (0,3,8),true,(333547/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,8),true,(333547/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(7133/20000)⟩,
    ⟨areaIndex (5,7,9),true,(68621/500000)⟩,
    ⟨areaIndex (5,6,9),true,(28751/200000)⟩,
    ⟨areaIndex (2,6,9),true,(47259/500000)⟩,
    ⟨areaIndex (2,5,9),true,(143787/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(189917/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(12227/100000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 21,[180,
    167,
    9],⟨areaIndex (0,3,9),true,(310477/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[165,
    7,
    100],⟨areaIndex (0,5,8),true,(375917/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[171,
    170,
    13],⟨areaIndex (0,7,8),true,(339911/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[172,
    170,
    13],⟨areaIndex (0,7,9),true,(312639/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[126,
    9,
    103],⟨areaIndex (2,5,8),true,(329787/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[109,
    13,
    102],⟨areaIndex (4,6,8),true,(18271/62500)⟩⟩,
    .regular ⟨.polynomial 13,[105,
    9,
    103],⟨areaIndex (5,6,8),true,(65951/200000)⟩⟩,
    .regular ⟨.polynomial 14,[106,
    9,
    103],⟨areaIndex (5,7,8),true,(161621/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,8),true,(161621/500000)⟩,
    ⟨areaIndex (5,6,8),true,(65951/200000)⟩,
    ⟨areaIndex (4,6,8),true,(18271/62500)⟩,
    ⟨areaIndex (2,5,8),true,(329787/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(312639/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(339911/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(375917/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(310477/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 15,[24,
    122,
    8,
    142,
    140],⟨areaIndex (0,3,7),true,(116409/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    118,
    15,
    127,
    101],⟨areaIndex (0,4,9),true,(29261/250000)⟩⟩,
    .regular ⟨.polynomial 5,[23,
    124,
    144,
    127,
    142],⟨areaIndex (3,5,7),true,(111467/1000000)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [4,
    127] ⟨areaIndex (3,5,6),true,(141637/1000000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [7,
    128] ⟨areaIndex (2,3,5),true,(141651/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[197,
    140,
    20,
    196,
    10,
    137,
    5],⟨areaIndex (6,7,8),true,(77009/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[198,
    141,
    21,
    197,
    10,
    137,
    16],⟨areaIndex (6,7,9),true,(25349/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[188,
    119,
    179,
    5,
    6,
    135,
    129],⟨areaIndex (3,7,9),true,(48839/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,7,9),true,(48839/500000)⟩,
    ⟨areaIndex (6,7,9),true,(25349/200000)⟩,
    ⟨areaIndex (6,7,8),true,(77009/500000)⟩,
    ⟨areaIndex (2,3,5),true,(141651/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(141637/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(111467/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29261/250000)⟩,
    ⟨areaIndex (0,3,7),true,(116409/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[172,
    4,
    163,
    171,
    165,
    134,
    125],⟨areaIndex (4,6,9),true,(106361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[167,
    11,
    159,
    169,
    203,
    193,
    15],⟨areaIndex (0,5,6),true,(122451/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[137,
    122,
    131,
    136,
    19,
    194,
    16],⟨areaIndex (0,5,9),true,(38099/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[138,
    123,
    132,
    137,
    6,
    150,
    14],⟨areaIndex (2,5,9),true,(28783/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[139,
    124,
    133,
    138,
    8,
    132,
    13],⟨areaIndex (5,6,9),true,(143907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[140,
    125,
    134,
    139,
    10,
    132,
    13],⟨areaIndex (5,7,9),true,(34341/250000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    202,
    10],⟨areaIndex (0,3,5),true,(11159/31250)⟩⟩,
    .regular ⟨.polynomial 10,[187,
    4,
    122],⟨areaIndex (0,5,8),true,(75299/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,8),true,(75299/200000)⟩,
    ⟨areaIndex (0,3,5),true,(11159/31250)⟩,
    ⟨areaIndex (5,7,9),true,(34341/250000)⟩,
    ⟨areaIndex (5,6,9),true,(143907/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(28783/200000)⟩,
    ⟨areaIndex (0,5,9),true,(38099/200000)⟩,
    ⟨areaIndex (0,5,6),true,(122451/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106361/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 11,[193,
    192,
    10],⟨areaIndex (0,7,8),true,(170009/500000)⟩⟩,
    .regular ⟨.polynomial 17,[194,
    192,
    10],⟨areaIndex (0,7,9),true,(62549/200000)⟩⟩,
    .regular ⟨.polynomial 12,[148,
    6,
    125],⟨areaIndex (2,5,8),true,(65983/200000)⟩⟩,
    .regular ⟨.polynomial 18,[131,
    10,
    124],⟨areaIndex (4,6,8),true,(292361/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[127,
    7,
    125],⟨areaIndex (5,6,8),true,(329907/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[128,
    7,
    125],⟨areaIndex (5,7,8),true,(80841/250000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    144,
    164,
    147,
    162],⟨areaIndex (3,5,7),true,(27881/250000)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [2,
    147] ⟨areaIndex (3,5,6),true,(70851/500000)⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,6),true,(70851/500000)⟩,
    ⟨areaIndex (3,5,7),true,(27881/250000)⟩,
    ⟨areaIndex (5,7,8),true,(80841/250000)⟩,
    ⟨areaIndex (5,6,8),true,(329907/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292361/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(65983/200000)⟩,
    ⟨areaIndex (0,7,9),true,(62549/200000)⟩,
    ⟨areaIndex (0,7,8),true,(170009/500000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    148] ⟨areaIndex (2,3,5),true,(70853/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[217,
    160,
    15,
    216,
    8,
    157,
    3],⟨areaIndex (6,7,8),true,(2407/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[218,
    161,
    16,
    217,
    8,
    157,
    12],⟨areaIndex (6,7,9),true,(63387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[191,
    3,
    182,
    190,
    184,
    153,
    144],⟨areaIndex (4,6,9),true,(106367/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[186,
    8,
    178,
    188,
    222,
    212,
    12],⟨areaIndex (0,5,6),true,(7657/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[156,
    141,
    150,
    155,
    14,
    213,
    13],⟨areaIndex (0,5,9),true,(47669/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[157,
    142,
    151,
    156,
    5,
    169,
    11],⟨areaIndex (2,5,9),true,(35987/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[158,
    143,
    152,
    157,
    7,
    151,
    10],⟨areaIndex (5,6,9),true,(71973/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,6,9),true,(71973/500000)⟩,
    ⟨areaIndex (2,5,9),true,(35987/250000)⟩,
    ⟨areaIndex (0,5,9),true,(47669/250000)⟩,
    ⟨areaIndex (0,5,6),true,(7657/62500)⟩,
    ⟨areaIndex (4,6,9),true,(106367/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(63387/500000)⟩,
    ⟨areaIndex (6,7,8),true,(2407/15625)⟩,
    ⟨areaIndex (2,3,5),true,(70853/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[159,
    144,
    153,
    158,
    9,
    151,
    10],⟨areaIndex (5,7,9),true,(34349/250000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    221,
    9],⟨areaIndex (0,3,5),true,(178607/500000)⟩⟩,
    .regular ⟨.polynomial 10,[206,
    4,
    141],⟨areaIndex (0,5,8),true,(94169/250000)⟩⟩,
    .regular ⟨.polynomial 11,[212,
    211,
    9],⟨areaIndex (0,7,8),true,(21253/62500)⟩⟩,
    .regular ⟨.polynomial 17,[213,
    211,
    9],⟨areaIndex (0,7,9),true,(156387/500000)⟩⟩,
    .regular ⟨.polynomial 12,[167,
    6,
    144],⟨areaIndex (2,5,8),true,(82487/250000)⟩⟩,
    .regular ⟨.polynomial 18,[150,
    10,
    143],⟨areaIndex (4,6,8),true,(292367/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[146,
    7,
    144],⟨areaIndex (5,6,8),true,(164973/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,6,8),true,(164973/500000)⟩,
    ⟨areaIndex (4,6,8),true,(292367/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(82487/250000)⟩,
    ⟨areaIndex (0,7,9),true,(156387/500000)⟩,
    ⟨areaIndex (0,7,8),true,(21253/62500)⟩,
    ⟨areaIndex (0,5,8),true,(94169/250000)⟩,
    ⟨areaIndex (0,3,5),true,(178607/500000)⟩,
    ⟨areaIndex (5,7,9),true,(34349/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 14,[147,
    7,
    144],⟨areaIndex (5,7,8),true,(80849/250000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    163,
    183,
    166,
    181],⟨areaIndex (3,5,7),true,(111539/1000000)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [2,
    166] ⟨areaIndex (3,5,6),true,(141719/1000000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    167] ⟨areaIndex (2,3,5),true,(3543/25000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[236,
    179,
    15,
    235,
    8,
    176,
    3],⟨areaIndex (6,7,8),true,(30811/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[237,
    180,
    16,
    236,
    8,
    176,
    12],⟨areaIndex (6,7,9),true,(63391/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[210,
    3,
    201,
    209,
    203,
    172,
    163],⟨areaIndex (4,6,9),true,(1662/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[205,
    8,
    197,
    207,
    241,
    231,
    12],⟨areaIndex (0,5,6),true,(12253/100000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,6),true,(12253/100000)⟩,
    ⟨areaIndex (4,6,9),true,(1662/15625)⟩,
    ⟨areaIndex (6,7,9),true,(63391/500000)⟩,
    ⟨areaIndex (6,7,8),true,(30811/200000)⟩,
    ⟨areaIndex (2,3,5),true,(3543/25000)⟩,
    ⟨areaIndex (3,5,6),true,(141719/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(111539/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(80849/250000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[175,
    160,
    169,
    174,
    14,
    232,
    13],⟨areaIndex (0,5,9),true,(190731/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[176,
    161,
    170,
    175,
    5,
    188,
    11],⟨areaIndex (2,5,9),true,(35989/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[177,
    162,
    171,
    176,
    7,
    170,
    10],⟨areaIndex (5,6,9),true,(35989/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[178,
    163,
    172,
    177,
    9,
    170,
    10],⟨areaIndex (5,7,9),true,(34351/250000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    240,
    9],⟨areaIndex (0,3,5),true,(357249/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[225,
    4,
    160],⟨areaIndex (0,5,8),true,(376731/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[231,
    230,
    9],⟨areaIndex (0,7,8),true,(68011/200000)⟩⟩,
    .regular ⟨.polynomial 17,[232,
    230,
    9],⟨areaIndex (0,7,9),true,(156391/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,9),true,(156391/500000)⟩,
    ⟨areaIndex (0,7,8),true,(68011/200000)⟩,
    ⟨areaIndex (0,5,8),true,(376731/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(357249/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(34351/250000)⟩,
    ⟨areaIndex (5,6,9),true,(35989/250000)⟩,
    ⟨areaIndex (2,5,9),true,(35989/250000)⟩,
    ⟨areaIndex (0,5,9),true,(190731/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 12,[186,
    6,
    163],⟨areaIndex (2,5,8),true,(82489/250000)⟩⟩,
    .regular ⟨.polynomial 18,[169,
    10,
    162],⟨areaIndex (4,6,8),true,(18273/62500)⟩⟩,
    .regular ⟨.polynomial 13,[165,
    7,
    163],⟨areaIndex (5,6,8),true,(82489/250000)⟩⟩,
    .regular ⟨.polynomial 14,[166,
    7,
    163],⟨areaIndex (5,7,8),true,(80851/250000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    182,
    202,
    185,
    200],⟨areaIndex (3,5,7),true,(55771/500000)⟩⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [2,
    185] ⟨areaIndex (3,5,6),true,(35431/250000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    186] ⟨areaIndex (2,3,5),true,(35431/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[255,
    198,
    15,
    254,
    8,
    195,
    3],⟨areaIndex (6,7,8),true,(154057/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (6,7,8),true,(154057/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(35431/250000)⟩,
    ⟨areaIndex (3,5,6),true,(35431/250000)⟩,
    ⟨areaIndex (3,5,7),true,(55771/500000)⟩,
    ⟨areaIndex (5,7,8),true,(80851/250000)⟩,
    ⟨areaIndex (5,6,8),true,(82489/250000)⟩,
    ⟨areaIndex (4,6,8),true,(18273/62500)⟩,
    ⟨areaIndex (2,5,8),true,(82489/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[256,
    199,
    16,
    255,
    8,
    195,
    12],⟨areaIndex (6,7,9),true,(1981/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[229,
    3,
    220,
    228,
    222,
    191,
    182],⟨areaIndex (4,6,9),true,(106369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[224,
    8,
    216,
    226,
    260,
    250,
    12],⟨areaIndex (0,5,6),true,(15317/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[194,
    179,
    188,
    193,
    14,
    251,
    13],⟨areaIndex (0,5,9),true,(190747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[195,
    180,
    189,
    194,
    5,
    207,
    11],⟨areaIndex (2,5,9),true,(143959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[196,
    181,
    190,
    195,
    7,
    189,
    10],⟨areaIndex (5,6,9),true,(143959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[197,
    182,
    191,
    196,
    9,
    189,
    10],⟨areaIndex (5,7,9),true,(68703/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,2,3,false⟩,[181,
    176,
    178,
    1,
    8,
    214,
    212],⟨areaIndex (2,3,9),true,(2501/25000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,9),true,(2501/25000)⟩,
    ⟨areaIndex (5,7,9),true,(68703/500000)⟩,
    ⟨areaIndex (5,6,9),true,(143959/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(143959/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(190747/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(15317/125000)⟩,
    ⟨areaIndex (4,6,9),true,(106369/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(1981/15625)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 8,[5,
    260,
    10],⟨areaIndex (0,3,5),true,(17863/50000)⟩⟩,
    .regular ⟨.polynomial 10,[245,
    5,
    180],⟨areaIndex (0,5,8),true,(376747/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[251,
    250,
    10],⟨areaIndex (0,7,8),true,(340057/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[230,
    238,
    13],⟨areaIndex (1,3,5),true,(81931/250000)⟩⟩,
    .regular ⟨.polynomial 12,[206,
    7,
    183],⟨areaIndex (2,5,8),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[189,
    11,
    182],⟨areaIndex (4,6,8),true,(292369/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[185,
    8,
    183],⟨areaIndex (5,6,8),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[186,
    8,
    183],⟨areaIndex (5,7,8),true,(161703/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,7,8),true,(161703/500000)⟩,
    ⟨areaIndex (5,6,8),true,(329959/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292369/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329959/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(81931/250000)⟩,
    ⟨areaIndex (0,7,8),true,(340057/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(376747/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(17863/50000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 5,[17,
    202,
    222,
    205,
    220],⟨areaIndex (3,5,7),true,(111543/1000000)⟩⟩,
    .support 24 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    208] ⟨areaIndex (3,4,6),true,(28673/200000)⟩,
    .support 6 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [3,
    206] ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    .support 7 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [6,
    207] ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[276,
    219,
    17,
    275,
    9,
    216,
    4],⟨areaIndex (6,7,8),true,(77029/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[243,
    7,
    235,
    245,
    279,
    269,
    11],⟨areaIndex (0,5,6),true,(61269/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[213,
    198,
    207,
    212,
    13,
    270,
    12],⟨areaIndex (0,5,9),true,(5961/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[214,
    199,
    208,
    213,
    11,
    248,
    240],⟨areaIndex (1,5,9),true,(241869/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,5,9),true,(241869/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(5961/31250)⟩,
    ⟨areaIndex (0,5,6),true,(61269/500000)⟩,
    ⟨areaIndex (6,7,8),true,(77029/500000)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    ⟨areaIndex (3,4,6),true,(28673/200000)⟩,
    ⟨areaIndex (3,5,7),true,(111543/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[215,
    200,
    209,
    214,
    7,
    207,
    8],⟨areaIndex (5,7,9),true,(137407/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[3,
    277,
    6],⟨areaIndex (0,3,5),true,(357263/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[262,
    3,
    197],⟨areaIndex (0,5,8),true,(23547/62500)⟩⟩,
    .regular ⟨.polynomial 11,[268,
    267,
    6],⟨areaIndex (0,7,8),true,(170029/500000)⟩⟩,
    .regular ⟨.polynomial 23,[247,
    255,
    9],⟨areaIndex (1,3,5),true,(13109/40000)⟩⟩,
    .regular ⟨.polynomial 14,[200,
    4,
    197],⟨areaIndex (5,7,8),true,(323407/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[101,
    211,
    7,
    220,
    194],⟨areaIndex (0,4,9),true,(2931/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[222,
    207,
    216,
    221,
    5,
    279,
    4],⟨areaIndex (0,5,9),true,(190753/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,9),true,(190753/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(2931/25000)⟩,
    ⟨areaIndex (5,7,8),true,(323407/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(13109/40000)⟩,
    ⟨areaIndex (0,7,8),true,(170029/500000)⟩,
    ⟨areaIndex (0,5,8),true,(23547/62500)⟩,
    ⟨areaIndex (0,3,5),true,(357263/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(137407/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 25,[268,
    1,
    208],⟨areaIndex (0,4,8),true,(7581/25000)⟩⟩,
    .regular ⟨.polynomial 10,[269,
    1,
    204],⟨areaIndex (0,5,8),true,(376753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[225,
    210,
    219,
    224,
    8,
    282,
    0],⟨areaIndex (0,5,9),true,(95377/500000)⟩⟩,
    .regular ⟨.polynomial 10,[271,
    0,
    206],⟨areaIndex (0,5,8),true,(188377/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[258,
    22,
    250,
    260,
    294,
    284,
    0],⟨areaIndex (0,5,6),true,(122539/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[0,
    292,
    236],⟨areaIndex (0,2,5),true,(308539/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,5),true,(308539/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(122539/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(188377/500000)⟩,
    ⟨areaIndex (0,5,9),true,(95377/500000)⟩,
    ⟨areaIndex (0,5,8),true,(376753/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(7581/25000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def bounds : List Endpoint := state25

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage40Coordinates.final_holds S ht hg
  have hs := Context15.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed90 S ht hg hbox hs,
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
  exact h26

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound106 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound116 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound125 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound126 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound147 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound171 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound172 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound239 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound242 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,9),false,(397597/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,6),false,(578783/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound257 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound267 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound268 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,9),false,(14469/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound379 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound386 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,9),true,(124477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound395 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,6,9),true,(47259/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound405 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound406 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,3,9),true,(310477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound433 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,7,9),true,(48839/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound532 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (6,7,9),true,(1981/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound536 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,9),true,(106369/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound540 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound541 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound543 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,9),true,(2501/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound552 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound554 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound559 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,6),true,(28673/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound560 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound561 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound565 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,9),true,(241869/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,7,9),true,(137407/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound573 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound574 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound575 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,7,8),true,(323407/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound576 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,4,9),true,(2931/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound580 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,4,8),true,(7581/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound582 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,9),true,(95377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound583 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,8),true,(188377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound584 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,6),true,(122539/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound585 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,2,5),true,(308539/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage40Areas
