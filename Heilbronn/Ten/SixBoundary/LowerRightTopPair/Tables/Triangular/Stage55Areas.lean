module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage42Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage55Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 55 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage55Areas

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
local notation "facts" => Context17.facts

theorem previous42 (hg : AllHold (SFact.Holds W) Context17.given) :
    AllHold (SFact.Holds W) Context15.given := by
  have hn : Context15.given.all (Context17.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(77385532053/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (77385532053/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound38 S ht (previous42 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(320724950411/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (320724950411/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(310477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound40 S ht (previous42 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(21803/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (21803/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(188377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound56 S ht (previous42 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound59 S ht (previous42 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound66 S ht (previous42 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound74 S ht (previous42 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound76 S ht (previous42 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound78 S ht (previous42 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound82 S ht (previous42 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound84 S ht (previous42 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound85 S ht (previous42 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound86 S ht (previous42 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound88 S ht (previous42 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound94 S ht (previous42 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(381801/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (381801/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound107 S ht (previous42 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound110 S ht (previous42 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound115 S ht (previous42 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound120 S ht (previous42 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound122 S ht (previous42 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound124 S ht (previous42 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound126 S ht (previous42 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound128 S ht (previous42 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(175389861377/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (175389861377/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound141 S ht (previous42 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound147 S ht (previous42 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound152 S ht (previous42 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),false,(14469/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound155 S ht (previous42 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound171 S ht (previous42 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound172 S ht (previous42 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound178 S ht (previous42 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),false,(578783/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound179 S ht (previous42 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),false,(397597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound185 S ht (previous42 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound188 S ht (previous42 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound189 S ht (previous42 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(48839/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound194 S ht (previous42 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(85405823543/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (85405823543/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound205 S ht (previous42 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound206 S ht (previous42 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(161145221661/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,6,8) true false [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10])] (161145221661/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(106369/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound210 S ht (previous42 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound211 S ht (previous42 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound217 S ht (previous42 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound220 S ht (previous42 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound221 S ht (previous42 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound222 S ht (previous42 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound229 S ht (previous42 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound231 S ht (previous42 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hbox : Box.Holds Stage55Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(2423/4000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(143959/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(351923/500000)⟩,
    ⟨areaIndex (5,6,8),true,(329959/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),false,(458581/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106369/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(161145221661/250000000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(289197/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(85405823543/250000000000)⟩,
    ⟨areaIndex (3,7,9),true,(48839/500000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(9109/20000)⟩,
    ⟨areaIndex (3,6,8),true,(147547/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(397597/1000000)⟩,
    ⟨areaIndex (3,5,6),false,(578783/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,7),true,(689/6250)⟩,
    ⟨areaIndex (3,4,6),false,(556937/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),false,(14469/20000)⟩,
    ⟨areaIndex (2,5,8),true,(329959/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),false,(311079/500000)⟩,
    ⟨areaIndex (2,4,6),false,(98149/200000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(175389861377/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(56691/500000)⟩,
    ⟨areaIndex (1,7,9),true,(75491/500000)⟩,
    ⟨areaIndex (1,7,8),true,(119497/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),false,(77681/100000)⟩,
    ⟨areaIndex (1,5,7),true,(61199/200000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(381801/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(125493/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,3,5),true,(13109/40000)⟩,
    ⟨areaIndex (1,3,4),true,(10617/31250)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(141847/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(28641/250000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,4),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(170029/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(17153/25000)⟩,
    ⟨areaIndex (0,5,8),true,(188377/500000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(310477/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(320724950411/500000000000)⟩,
    ⟨areaIndex (0,3,8),true,(333547/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,9),false,(77385532053/125000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,4,9) 6
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,5,9) 6
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨8,1,4,6,9⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,2,6,8)
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,4,6,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (4,6,8,9)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def terms7 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms8 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation9 : Relation := .affine (0,1,6,8)
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,5,8,9)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,0,3,4,8⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def terms13 : SignedPoly := [((1),[(0,1,8),
    (0,3,8)]),
    ((-1023/1000),[(0,1,8)]),
    ((1023/1000),[(0,1,3)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((-1),[(1,4,9),
    (0,1,9)]),
    ((1023/1000),[(1,4,9)]),
    ((-1023/1000),[(0,4,9)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .affine (0,3,6,9)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,4,8,9)
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .fan (1,4,8) 6
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,2,4,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,3,4,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,2,5,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,3,5,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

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
    clause21]

def steps0 : List Step := [.regular ⟨.polynomial 0,[49,
    10,
    42],⟨areaIndex (1,4,9),true,(292369/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[46,
    5,
    43],⟨areaIndex (1,5,9),true,(329959/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[51,
    41,
    50,
    44,
    48],⟨areaIndex (1,6,8),true,(27687/250000)⟩⟩,
    .regular ⟨.polynomial 3,[51,
    3,
    0,
    11,
    14],⟨areaIndex (1,8,9),true,(57971/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[57,
    26,
    49,
    56,
    3,
    27,
    18],⟨areaIndex (4,6,9),true,(30557/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,1,8,false⟩,[51,
    0,
    47,
    54,
    53,
    1],⟨areaIndex (1,6,8),true,(1111/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,4,5,true⟩,[52,
    1,
    48,
    55,
    56,
    19],⟨areaIndex (4,5,6),false,(158317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,5),6,2,8,false⟩,[50,
    11,
    49,
    52,
    65,
    36,
    34],⟨areaIndex (2,6,8),true,(25073/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,8),true,(25073/200000)⟩,
    ⟨areaIndex (4,5,6),false,(158317/500000)⟩,
    ⟨areaIndex (1,6,8),true,(1111/10000)⟩,
    ⟨areaIndex (4,6,9),true,(30557/250000)⟩,
    ⟨areaIndex (1,8,9),true,(57971/500000)⟩,
    ⟨areaIndex (1,6,8),true,(27687/250000)⟩,
    ⟨areaIndex (1,5,9),true,(329959/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(292369/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,8,false⟩,[19,
    8,
    16,
    3,
    56,
    2],⟨areaIndex (1,8,9),true,(115993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,4,5,true⟩,[20,
    9,
    17,
    4,
    2,
    24],⟨areaIndex (4,5,9),false,(288729/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[87,
    76,
    2],⟨areaIndex (0,2,8),true,(62273/200000)⟩⟩,
    .regular ⟨.polynomial 5,[60,
    53,
    6],⟨areaIndex (1,4,9),true,(77057/250000)⟩⟩,
    .regular ⟨.polynomial 6,[20,
    7,
    12],⟨areaIndex (4,6,8),true,(77057/250000)⟩⟩,
    .regular ⟨.polynomial 2,[62,
    4,
    61,
    55,
    59],⟨areaIndex (1,6,8),true,(111107/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[62,
    14,
    0,
    22,
    25],⟨areaIndex (1,8,9),true,(57997/500000)⟩⟩,
    .support 7 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [4,
    89] ⟨areaIndex (0,2,3),true,(11613/100000)⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,3),true,(11613/100000)⟩,
    ⟨areaIndex (1,8,9),true,(57997/500000)⟩,
    ⟨areaIndex (1,6,8),true,(111107/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77057/250000)⟩,
    ⟨areaIndex (1,4,9),true,(77057/250000)⟩,
    ⟨areaIndex (0,2,8),true,(62273/200000)⟩,
    ⟨areaIndex (4,5,9),false,(288729/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(115993/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    40] ⟨areaIndex (3,4,6),true,(151141/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[95,
    59,
    82,
    96,
    6,
    75,
    44],⟨areaIndex (2,6,8),true,(64521/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[71,
    40,
    63,
    70,
    6,
    41,
    32],⟨areaIndex (4,6,9),true,(62277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[66,
    27,
    4,
    7,
    99,
    91,
    88],⟨areaIndex (0,5,9),true,(1909/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,4,5,true⟩,[66,
    1,
    62,
    69,
    70,
    10],⟨areaIndex (4,5,6),false,(31657/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,4,5,true⟩,[32,
    21,
    29,
    2,
    0,
    36],⟨areaIndex (4,5,9),false,(3609/12500)⟩⟩,
    .regular ⟨.polynomial 9,[101,
    88,
    8],⟨areaIndex (0,1,8),true,(297107/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[100,
    89,
    5],⟨areaIndex (0,2,8),true,(157521/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,8),true,(157521/500000)⟩,
    ⟨areaIndex (0,1,8),true,(297107/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(3609/12500)⟩,
    ⟨areaIndex (4,5,6),false,(31657/100000)⟩,
    ⟨areaIndex (0,5,9),true,(1909/10000)⟩,
    ⟨areaIndex (4,6,9),true,(62277/500000)⟩,
    ⟨areaIndex (2,6,8),true,(64521/500000)⟩,
    ⟨areaIndex (3,4,6),true,(151141/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 10,[87,
    4,
    27],⟨areaIndex (0,5,8),true,(3769/10000)⟩⟩,
    .regular ⟨.polynomial 5,[74,
    67,
    6],⟨areaIndex (1,4,9),true,(155277/500000)⟩⟩,
    .regular ⟨.polynomial 6,[34,
    7,
    26],⟨areaIndex (4,6,8),true,(155277/500000)⟩⟩,
    .regular ⟨.polynomial 11,[11,
    44,
    102,
    63,
    61],⟨areaIndex (0,3,7),true,(5961/50000)⟩⟩,
    .regular ⟨.polynomial 12,[104,
    1,
    94,
    11,
    46],⟨areaIndex (0,4,6),true,(3771/40000)⟩⟩,
    .support 13 ⟨areaIndex (0,1,8),areaIndex (0,3,8),areaIndex (0,1,3),(1023/1000)⟩ [6,
    103] ⟨areaIndex (0,1,3),true,(27703/250000)⟩,
    .support 14 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [4,
    108] ⟨areaIndex (0,4,9),true,(122617/1000000)⟩,
    .support 7 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [7,
    105] ⟨areaIndex (0,2,3),true,(117501/1000000)⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,3),true,(117501/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(122617/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(27703/250000)⟩,
    ⟨areaIndex (0,4,6),true,(3771/40000)⟩,
    ⟨areaIndex (0,3,7),true,(5961/50000)⟩,
    ⟨areaIndex (4,6,8),true,(155277/500000)⟩,
    ⟨areaIndex (1,4,9),true,(155277/500000)⟩,
    ⟨areaIndex (0,5,8),true,(3769/10000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [5,
    56] ⟨areaIndex (3,4,6),true,(76141/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[111,
    75,
    98,
    112,
    9,
    91,
    60],⟨areaIndex (2,6,8),true,(64797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[105,
    46,
    101,
    5,
    107,
    57,
    50],⟨areaIndex (3,6,9),true,(31121/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[105,
    43,
    98,
    4,
    7,
    60,
    52],⟨areaIndex (3,7,9),true,(98001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[89,
    58,
    81,
    88,
    10,
    59,
    50],⟨areaIndex (4,6,9),true,(24979/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[84,
    45,
    22,
    11,
    117,
    109,
    12],⟨areaIndex (0,5,9),true,(19169/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,4,5,true⟩,[84,
    1,
    80,
    87,
    88,
    16],⟨areaIndex (4,5,6),false,(316569/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[116,
    105,
    5],⟨areaIndex (0,2,8),true,(157797/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,8),true,(157797/500000)⟩,
    ⟨areaIndex (4,5,6),false,(316569/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(19169/100000)⟩,
    ⟨areaIndex (4,6,9),true,(24979/200000)⟩,
    ⟨areaIndex (3,7,9),true,(98001/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(31121/250000)⟩,
    ⟨areaIndex (2,6,8),true,(64797/500000)⟩,
    ⟨areaIndex (3,4,6),true,(76141/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 15,[116,
    105,
    5],⟨areaIndex (0,3,9),true,(77621/250000)⟩⟩,
    .regular ⟨.polynomial 10,[104,
    3,
    44],⟨areaIndex (0,5,8),true,(37769/100000)⟩⟩,
    .regular ⟨.polynomial 5,[91,
    84,
    5],⟨areaIndex (1,4,9),true,(62179/200000)⟩⟩,
    .regular ⟨.polynomial 6,[51,
    6,
    43],⟨areaIndex (4,6,8),true,(62179/200000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    61,
    119,
    80,
    78],⟨areaIndex (0,3,7),true,(119583/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[121,
    1,
    111,
    12,
    63],⟨areaIndex (0,4,6),true,(94577/1000000)⟩⟩,
    .support 14 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [3,
    124] ⟨areaIndex (0,4,9),true,(1918/15625)⟩,
    .support 7 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [7,
    121] ⟨areaIndex (0,2,3),true,(117707/1000000)⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,3),true,(117707/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(1918/15625)⟩,
    ⟨areaIndex (0,4,6),true,(94577/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(119583/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(62179/200000)⟩,
    ⟨areaIndex (1,4,9),true,(62179/200000)⟩,
    ⟨areaIndex (0,5,8),true,(37769/100000)⟩,
    ⟨areaIndex (0,3,9),true,(77621/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [4,
    72] ⟨areaIndex (3,4,6),true,(152449/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[127,
    91,
    114,
    128,
    9,
    107,
    76],⟨areaIndex (2,6,8),true,(129677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[121,
    62,
    117,
    4,
    9,
    73,
    14],⟨areaIndex (3,6,9),true,(62261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,3,false⟩,[121,
    59,
    114,
    4,
    3,
    89,
    86],⟨areaIndex (2,3,9),true,(20177/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[122,
    60,
    115,
    5,
    7,
    77,
    69],⟨areaIndex (3,7,9),true,(98043/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[106,
    75,
    98,
    105,
    10,
    76,
    67],⟨areaIndex (4,6,9),true,(24989/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[101,
    62,
    39,
    11,
    134,
    126,
    12],⟨areaIndex (0,5,9),true,(192073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,9,4),6,2,3,false⟩,[101,
    1,
    97,
    104,
    117,
    93,
    3],⟨areaIndex (2,3,6),true,(100101/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,6),true,(100101/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(192073/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(24989/200000)⟩,
    ⟨areaIndex (3,7,9),true,(98043/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(20177/200000)⟩,
    ⟨areaIndex (3,6,9),true,(62261/500000)⟩,
    ⟨areaIndex (2,6,8),true,(129677/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(152449/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 4,[133,
    122,
    6],⟨areaIndex (0,2,8),true,(315677/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[133,
    122,
    6],⟨areaIndex (0,3,9),true,(155261/500000)⟩⟩,
    .regular ⟨.polynomial 10,[121,
    3,
    61],⟨areaIndex (0,5,8),true,(378073/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[108,
    101,
    5],⟨areaIndex (1,4,9),true,(62189/200000)⟩⟩,
    .regular ⟨.polynomial 6,[68,
    6,
    60],⟨areaIndex (4,6,8),true,(62189/200000)⟩⟩,
    .regular ⟨.polynomial 11,[13,
    78,
    136,
    97,
    95],⟨areaIndex (0,3,7),true,(59819/500000)⟩⟩,
    .regular ⟨.polynomial 12,[138,
    1,
    128,
    13,
    80],⟨areaIndex (0,4,6),true,(47311/500000)⟩⟩,
    .support 14 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [3,
    141] ⟨areaIndex (0,4,9),true,(122771/1000000)⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,9),true,(122771/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(47311/500000)⟩,
    ⟨areaIndex (0,3,7),true,(59819/500000)⟩,
    ⟨areaIndex (4,6,8),true,(62189/200000)⟩,
    ⟨areaIndex (1,4,9),true,(62189/200000)⟩,
    ⟨areaIndex (0,5,8),true,(378073/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(155261/500000)⟩,
    ⟨areaIndex (0,2,8),true,(315677/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.support 7 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [7,
    138] ⟨areaIndex (0,2,3),true,(58869/500000)⟩,
    .support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [4,
    89] ⟨areaIndex (3,4,6),true,(76237/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[144,
    108,
    131,
    145,
    9,
    124,
    93],⟨areaIndex (2,6,8),true,(12969/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[138,
    79,
    134,
    4,
    9,
    90,
    14],⟨areaIndex (3,6,9),true,(31133/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,3,false⟩,[138,
    76,
    131,
    4,
    3,
    106,
    103],⟨areaIndex (2,3,9),true,(100889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[139,
    77,
    132,
    5,
    7,
    94,
    86],⟨areaIndex (3,7,9),true,(98049/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[123,
    92,
    115,
    122,
    10,
    93,
    84],⟨areaIndex (4,6,9),true,(15619/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[118,
    79,
    56,
    11,
    151,
    143,
    12],⟨areaIndex (0,5,9),true,(96111/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,9),true,(96111/500000)⟩,
    ⟨areaIndex (4,6,9),true,(15619/125000)⟩,
    ⟨areaIndex (3,7,9),true,(98049/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(100889/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(31133/250000)⟩,
    ⟨areaIndex (2,6,8),true,(12969/100000)⟩,
    ⟨areaIndex (3,4,6),true,(76237/500000)⟩,
    ⟨areaIndex (0,2,3),true,(58869/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 4,[149,
    138,
    5],⟨areaIndex (0,2,8),true,(31569/100000)⟩⟩,
    .regular ⟨.polynomial 15,[149,
    138,
    5],⟨areaIndex (0,3,9),true,(77633/250000)⟩⟩,
    .regular ⟨.polynomial 10,[137,
    2,
    77],⟨areaIndex (0,5,8),true,(189111/500000)⟩⟩,
    .regular ⟨.polynomial 5,[124,
    117,
    4],⟨areaIndex (1,4,9),true,(38869/125000)⟩⟩,
    .regular ⟨.polynomial 6,[84,
    5,
    76],⟨areaIndex (4,6,8),true,(38869/125000)⟩⟩,
    .regular ⟨.polynomial 11,[12,
    94,
    152,
    113,
    111],⟨areaIndex (0,3,7),true,(59823/500000)⟩⟩,
    .regular ⟨.polynomial 12,[154,
    1,
    144,
    12,
    96],⟨areaIndex (0,4,6),true,(23657/250000)⟩⟩,
    .support 14 ⟨areaIndex (1,4,9),areaIndex (0,1,9),areaIndex (0,4,9),(1023/1000)⟩ [3,
    157] ⟨areaIndex (0,4,9),true,(61387/500000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,9),true,(61387/500000)⟩,
    ⟨areaIndex (0,4,6),true,(23657/250000)⟩,
    ⟨areaIndex (0,3,7),true,(59823/500000)⟩,
    ⟨areaIndex (4,6,8),true,(38869/125000)⟩,
    ⟨areaIndex (1,4,9),true,(38869/125000)⟩,
    ⟨areaIndex (0,5,8),true,(189111/500000)⟩,
    ⟨areaIndex (0,3,9),true,(77633/250000)⟩,
    ⟨areaIndex (0,2,8),true,(31569/100000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [3,
    104] ⟨areaIndex (3,4,6),true,(152477/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,2,8,false⟩,[159,
    123,
    146,
    160,
    8,
    139,
    108],⟨areaIndex (2,6,8),true,(32423/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[153,
    94,
    149,
    3,
    8,
    105,
    12],⟨areaIndex (3,6,9),true,(62267/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[153,
    91,
    146,
    3,
    5,
    108,
    100],⟨areaIndex (3,7,9),true,(1961/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[137,
    106,
    129,
    136,
    8,
    107,
    98],⟨areaIndex (4,6,9),true,(124953/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[132,
    93,
    70,
    9,
    165,
    157,
    10],⟨areaIndex (0,5,9),true,(48069/250000)⟩⟩,
    .regular ⟨.polynomial 4,[163,
    152,
    4],⟨areaIndex (0,2,8),true,(78923/250000)⟩⟩,
    .regular ⟨.polynomial 15,[163,
    152,
    4],⟨areaIndex (0,3,9),true,(155267/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,9),true,(155267/500000)⟩,
    ⟨areaIndex (0,2,8),true,(78923/250000)⟩,
    ⟨areaIndex (0,5,9),true,(48069/250000)⟩,
    ⟨areaIndex (4,6,9),true,(124953/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(1961/20000)⟩,
    ⟨areaIndex (3,6,9),true,(62267/500000)⟩,
    ⟨areaIndex (2,6,8),true,(32423/250000)⟩,
    ⟨areaIndex (3,4,6),true,(152477/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 10,[151,
    2,
    91],⟨areaIndex (0,5,8),true,(94569/250000)⟩⟩,
    .regular ⟨.polynomial 5,[138,
    131,
    4],⟨areaIndex (1,4,9),true,(310953/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[137,
    0,
    98],⟨areaIndex (1,8,9),false,(489411/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[99,
    6,
    91],⟨areaIndex (4,6,8),true,(310953/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[139,
    141,
    0],⟨areaIndex (1,6,8),false,(489411/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[169,
    1,
    159,
    12,
    111],⟨areaIndex (0,4,6),true,(94629/1000000)⟩⟩,
    .support 8 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [2,
    118] ⟨areaIndex (3,4,6),true,(76239/500000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,9,false⟩,[166,
    107,
    162,
    1,
    7,
    118,
    11],⟨areaIndex (3,6,9),true,(24907/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,9),true,(24907/200000)⟩,
    ⟨areaIndex (3,4,6),true,(76239/500000)⟩,
    ⟨areaIndex (0,4,6),true,(94629/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(489411/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(310953/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(489411/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(310953/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(94569/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[143,
    104,
    81,
    6,
    176,
    168,
    7],⟨areaIndex (0,5,9),true,(38459/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,8,true⟩,[144,
    105,
    82,
    7,
    74,
    167],⟨areaIndex (0,8,9),false,(82349/200000)⟩⟩,
    .regular ⟨.polynomial 18,[4,
    175,
    131],⟨areaIndex (0,2,4),true,(280629/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    175,
    4],⟨areaIndex (0,3,4),true,(340107/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[176,
    165,
    4],⟨areaIndex (0,3,9),true,(62107/200000)⟩⟩,
    .regular ⟨.polynomial 10,[164,
    4,
    104],⟨areaIndex (0,5,8),true,(75659/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[149,
    110,
    87,
    12,
    182,
    174,
    0],⟨areaIndex (0,5,9),true,(96151/500000)⟩⟩,
    .regular ⟨.polynomial 10,[166,
    0,
    106],⟨areaIndex (0,5,8),true,(189151/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,8),true,(189151/500000)⟩,
    ⟨areaIndex (0,5,9),true,(96151/500000)⟩,
    ⟨areaIndex (0,5,8),true,(75659/200000)⟩,
    ⟨areaIndex (0,3,9),true,(62107/200000)⟩,
    ⟨areaIndex (0,3,4),true,(340107/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(280629/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(82349/200000)⟩,
    ⟨areaIndex (0,5,9),true,(38459/200000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),6,0,5,true⟩,[151,
    12,
    90,
    153,
    184,
    176,
    0],⟨areaIndex (0,5,6),true,(1227/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[152,
    113,
    90,
    15,
    185,
    177,
    1],⟨areaIndex (0,5,9),true,(38461/200000)⟩⟩,
    .regular ⟨.polynomial 20,[1,
    183,
    136],⟨areaIndex (0,2,5),true,(3087/10000)⟩⟩,
    .regular ⟨.polynomial 21,[2,
    183,
    129],⟨areaIndex (0,3,5),true,(14297/40000)⟩⟩,
    .regular ⟨.polynomial 10,[171,
    2,
    111],⟨areaIndex (0,5,8),true,(75661/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,5,true⟩,[156,
    117,
    94,
    19,
    189,
    181,
    0],⟨areaIndex (0,5,9),true,(96153/500000)⟩⟩,
    .regular ⟨.polynomial 10,[173,
    0,
    113],⟨areaIndex (0,5,8),true,(189153/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,8),true,(189153/500000)⟩,
    ⟨areaIndex (0,5,9),true,(96153/500000)⟩,
    ⟨areaIndex (0,5,8),true,(75661/200000)⟩,
    ⟨areaIndex (0,3,5),true,(14297/40000)⟩,
    ⟨areaIndex (0,2,5),true,(3087/10000)⟩,
    ⟨areaIndex (0,5,9),true,(38461/200000)⟩,
    ⟨areaIndex (0,5,6),true,(1227/10000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def bounds : List Endpoint := state13

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage55Coordinates.final_holds S ht hg
  have hs := Context17.facts_hold S ht hg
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
  exact h14

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound115 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound128 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound130 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound143 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound149 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound157 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,5,9),false,(14469/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound173 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound180 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound181 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,5,6),false,(578783/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound187 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,5,9),false,(397597/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound213 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound222 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,5,9),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound273 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,6,8),true,(111107/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound274 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,8,9),true,(57997/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound293 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,1,8),true,(297107/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound306 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,1,3),true,(27703/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound324 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (4,5,6),false,(316569/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,3,6),true,(100101/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound387 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (2,3,9),true,(100889/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound420 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (4,6,9),true,(124953/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound427 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,2,8),true,(78923/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound435 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,4,9),true,(310953/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound436 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,8,9),false,(489411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound437 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (4,6,8),true,(310953/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound438 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (1,6,8),false,(489411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound442 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,4,6),true,(76239/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound445 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (3,6,9),true,(24907/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound449 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,8,9),false,(82349/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound451 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,2,4),true,(280629/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,3,4),true,(340107/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound455 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,3,9),true,(62107/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound466 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,5,6),true,(1227/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound468 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,2,5),true,(3087/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound469 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,3,5),true,(14297/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound472 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,5,9),true,(96153/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound473 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) :
    (⟨areaIndex (0,5,8),true,(189153/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage55Areas
