module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage83Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage84Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 84 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage84Areas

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
local notation "facts" => Context29.facts

theorem previous83 (hg : AllHold (SFact.Holds W) Context29.given) :
    AllHold (SFact.Holds W) Context29.given := by
  have hn : Context29.given.all (Context29.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound515 S ht (previous83 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(69929/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound506 S ht (previous83 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound517 S ht (previous83 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(78247/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound615 S ht (previous83 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(330823/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound286 S ht (previous83 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(50435417727/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (50435417727/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound500 S ht (previous83 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(19107/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound611 S ht (previous83 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound635 S ht (previous83 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound636 S ht (previous83 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(6509/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound634 S ht (previous83 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(28349/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound627 S ht (previous83 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(371311/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound616 S ht (previous83 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(153497/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound629 S ht (previous83 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(71757/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound630 S ht (previous83 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(169369/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound598 S ht (previous83 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound156 S ht (previous83 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(52583/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound553 S ht (previous83 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(12859/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound608 S ht (previous83 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,7,8) false false [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10])] (76672908651/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(31747/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound609 S ht (previous83 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(144823/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound247 S ht (previous83 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(4977/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound580 S ht (previous83 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound217 S ht (previous83 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound226 S ht (previous83 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given)
    (hbox : Box.Holds Stage84Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(117817/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage83Areas.bound585 S ht (previous83 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(117817/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(55629/500000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(4977/40000)⟩,
    ⟨areaIndex (4,6,8),true,(144823/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(31747/250000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),false,(76672908651/250000000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,6),true,(12859/100000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(52583/500000)⟩,
    ⟨areaIndex (2,5,9),true,(52381/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),true,(169369/500000)⟩,
    ⟨areaIndex (1,4,7),true,(71757/200000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),true,(153497/500000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(371311/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(28349/200000)⟩,
    ⟨areaIndex (1,2,6),true,(6509/50000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(15809/50000)⟩,
    ⟨areaIndex (1,2,4),true,(15809/50000)⟩,
    ⟨areaIndex (0,7,9),true,(19107/125000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(50435417727/62500000000)⟩,
    ⟨areaIndex (0,4,8),true,(330823/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(78247/250000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(69929/500000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩]

def relation0 : Relation := .affine (1,3,4,6)
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .affine (1,4,6,9)
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨3,1,4,8,9⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,8,9)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def terms4 : SignedPoly := [((-1),[(1,3,8),
    (3,7,8)]),
    ((-1023/1000),[(1,3,8)]),
    ((1023/1000),[(1,7,8)])]
def clause4 : Clause := [(terms4.index facts).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4]

def steps0 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[35,
    5,
    33,
    38,
    43,
    26,
    24],⟨areaIndex (1,3,6),true,(18717/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[36,
    6,
    34,
    39,
    43,
    22,
    20],⟨areaIndex (1,6,9),true,(3033/25000)⟩⟩,
    .regular ⟨.polynomial 0,[25,
    1,
    14],⟨areaIndex (1,3,4),true,(185663/500000)⟩⟩,
    .regular ⟨.polynomial 1,[26,
    1,
    7],⟨areaIndex (1,4,9),true,(67749/200000)⟩⟩,
    .regular ⟨.polynomial 2,[1,
    12,
    28,
    14,
    15],⟨areaIndex (1,3,9),true,(120997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[40,
    10,
    38,
    43,
    48,
    2,
    29],⟨areaIndex (1,3,6),true,(74869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,9,false⟩,[41,
    11,
    39,
    44,
    48,
    2,
    25],⟨areaIndex (1,6,9),true,(121321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[36,
    23,
    27,
    35,
    4,
    25,
    20],⟨areaIndex (3,4,6),true,(8037/62500)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6),true,(8037/62500)⟩,
    ⟨areaIndex (1,6,9),true,(121321/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(74869/500000)⟩,
    ⟨areaIndex (1,3,9),true,(120997/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(67749/200000)⟩,
    ⟨areaIndex (1,3,4),true,(185663/500000)⟩,
    ⟨areaIndex (1,6,9),true,(3033/25000)⟩,
    ⟨areaIndex (1,3,6),true,(18717/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,9,true⟩,[37,
    24,
    28,
    36,
    4,
    25,
    15],⟨areaIndex (4,6,9),true,(62213/500000)⟩⟩,
    .regular ⟨.polynomial 0,[32,
    3,
    1],⟨areaIndex (1,3,4),true,(37133/100000)⟩⟩,
    .regular ⟨.polynomial 3,[29,
    5,
    18],⟨areaIndex (1,3,8),true,(306997/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[34,
    4,
    2],⟨areaIndex (1,4,9),true,(338747/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[2,
    20,
    1,
    22,
    23],⟨areaIndex (1,3,9),true,(60499/500000)⟩⟩,
    .support 4 ⟨areaIndex (1,3,8),areaIndex (3,7,8),areaIndex (1,7,8),(1023/1000)⟩ [2,
    22] ⟨areaIndex (1,7,8),true,(2687/12500)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[43,
    30,
    34,
    42,
    4,
    32,
    27],⟨areaIndex (3,4,6),true,(128593/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,7,false⟩,[26,
    18,
    23,
    25,
    40,
    37,
    1],⟨areaIndex (1,7,9),true,(32433/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,7,9),true,(32433/200000)⟩,
    ⟨areaIndex (3,4,6),true,(128593/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(2687/12500)⟩,
    ⟨areaIndex (1,3,9),true,(60499/500000)⟩,
    ⟨areaIndex (1,4,9),true,(338747/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(306997/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(37133/100000)⟩,
    ⟨areaIndex (4,6,9),true,(62213/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 0,[39,
    10,
    1],⟨areaIndex (1,3,4),true,(371331/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[36,
    4,
    25],⟨areaIndex (1,3,8),true,(153499/500000)⟩⟩,
    .regular ⟨.polynomial 2,[1,
    26,
    0,
    28,
    29],⟨areaIndex (1,3,9),true,(120999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),6,1,3,false⟩,[54,
    24,
    52,
    57,
    62,
    2,
    1],⟨areaIndex (1,3,6),true,(149739/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[43,
    0,
    5],⟨areaIndex (1,3,4),true,(92833/250000)⟩⟩,
    .regular ⟨.polynomial 3,[40,
    2,
    29],⟨areaIndex (1,3,8),true,(306999/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,8),true,(306999/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(92833/250000)⟩,
    ⟨areaIndex (1,3,6),true,(149739/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(120999/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(153499/500000)⟩,
    ⟨areaIndex (1,3,4),true,(371331/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def bounds : List Endpoint := state2

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage84Coordinates.final_holds S ht hg
  have hs := Context29.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed43 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  exact h3

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,2,9),true,(69929/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,4,7),true,(78247/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,4,8),true,(330823/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (0,7,9),true,(19107/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,4),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,5),true,(15809/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,2,9),true,(28349/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,4,7),true,(71757/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound156 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (2,5,9),true,(52381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound162 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (2,6,9),true,(52583/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,6,7),true,(31747/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (5,7,9),true,(55629/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (6,7,9),true,(117817/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound246 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,6,9),true,(121321/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,4,9),true,(338747/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound261 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,7,9),true,(32433/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound268 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,3,6),true,(149739/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound269 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,3,4),true,(92833/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound271 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context29.given) :
    (⟨areaIndex (1,3,8),true,(306999/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage84Areas
