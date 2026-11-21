module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 47 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Areas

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
local notation "facts" => Context16.facts

theorem previous46 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(712614573179/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (712614573179/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(205099/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1489 S ht (previous46 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(343229/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1510 S ht (previous46 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(324341/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1511 S ht (previous46 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(16089625423/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (16089625423/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(36529/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1438 S ht (previous46 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(13597/15625)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (13597/15625)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(342069/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1523 S ht (previous46 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(40477/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1439 S ht (previous46 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(97117/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1491 S ht (previous46 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(70243/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1534 S ht (previous46 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(111401/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1477 S ht (previous46 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(186283/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1457 S ht (previous46 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(356307242283/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (356307242283/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(19983/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1459 S ht (previous46 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(400519/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1460 S ht (previous46 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(178491/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (178491/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(102473/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1493 S ht (previous46 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(191678444357/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (191678444357/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(47177134701/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (47177134701/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(15141/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1538 S ht (previous46 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(324341/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1513 S ht (previous46 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(666511780409/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (666511780409/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(43129/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1524 S ht (previous46 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(178491/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (178491/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(80801/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1269 S ht (previous46 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(51529098231/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (51529098231/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(249088003083/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (249088003083/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(256799/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1381 S ht (previous46 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(17439/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1537 S ht (previous46 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(187203/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1536 S ht (previous46 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(379029792207/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (379029792207/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(60353/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1400 S ht (previous46 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(546509/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1382 S ht (previous46 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(154373/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1543 S ht (previous46 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(162287/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1504 S ht (previous46 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(12393571053/40000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (12393571053/40000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(115697/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1485 S ht (previous46 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(157137/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1541 S ht (previous46 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(94371/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1545 S ht (previous46 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(24863/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1529 S ht (previous46 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(106404671751/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (106404671751/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(861/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1502 S ht (previous46 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(304851/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1497 S ht (previous46 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(104091131943/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (104091131943/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(64087/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1498 S ht (previous46 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583173/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583173/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(157229/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1506 S ht (previous46 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(54939/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1436 S ht (previous46 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(144639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1482 S ht (previous46 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(39793/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1405 S ht (previous46 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(2426942127/3125000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (2426942127/3125000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(361207/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1466 S ht (previous46 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(76221/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1446 S ht (previous46 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(388439/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1531 S ht (previous46 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(158233/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage46Areas.bound1509 S ht (previous46 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage47Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(158233/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(388439/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76221/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361207/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(2426942127/3125000000)⟩,
    ⟨areaIndex (4,6,8),true,(39793/125000)⟩,
    ⟨areaIndex (4,6,7),true,(144639/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(54939/500000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(157229/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(583173/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(64087/200000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(104091131943/200000000000)⟩,
    ⟨areaIndex (3,4,8),true,(304851/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(861/6250)⟩,
    ⟨areaIndex (2,7,9),false,(106404671751/250000000000)⟩,
    ⟨areaIndex (2,7,9),true,(24863/250000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(94371/250000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(157137/500000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(115697/1000000)⟩,
    ⟨areaIndex (2,3,8),false,(12393571053/40000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(162287/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(154373/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546509/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(60353/200000)⟩,
    ⟨areaIndex (1,7,9),false,(379029792207/500000000000)⟩,
    ⟨areaIndex (1,7,9),true,(187203/500000)⟩,
    ⟨areaIndex (1,7,8),true,(17439/100000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(256799/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(249088003083/250000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(51529098231/125000000000)⟩,
    ⟨areaIndex (1,5,6),true,(80801/500000)⟩,
    ⟨areaIndex (1,4,8),false,(178491/200000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(43129/100000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(666511780409/1000000000000)⟩,
    ⟨areaIndex (1,3,9),true,(324341/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(15141/100000)⟩,
    ⟨areaIndex (1,3,7),false,(47177134701/100000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(191678444357/200000000000)⟩,
    ⟨areaIndex (1,3,5),true,(102473/250000)⟩,
    ⟨areaIndex (1,3,4),false,(178491/200000)⟩,
    ⟨areaIndex (1,3,4),true,(400519/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(19983/62500)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(356307242283/500000000000)⟩,
    ⟨areaIndex (1,2,4),true,(186283/500000)⟩,
    ⟨areaIndex (1,2,3),true,(111401/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(70243/200000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(97117/250000)⟩,
    ⟨areaIndex (0,5,6),true,(40477/250000)⟩,
    ⟨areaIndex (0,4,8),true,(342069/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(13597/15625)⟩,
    ⟨areaIndex (0,4,6),true,(36529/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(16089625423/25000000000)⟩,
    ⟨areaIndex (0,3,9),true,(324341/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343229/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(205099/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(712614573179/1000000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨1,2,3,4,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨7,1,2,3,9⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨8,1,3,4,7⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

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

def terms20 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,3,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,6,8)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,3,6,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,5,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,6,7,8)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,2,4,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,2,6,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,3,4,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,3,5,6)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,4,6,7)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,6,7,9)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,6,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (2,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (2,5,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (3,4,8,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (3,5,8,9)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (4,6,8,9)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (5,6,8,9)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (5,7,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def terms44 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause44 : Clause := [(terms44.index facts).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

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
    clause45]

def steps0 : List Step := [.regular ⟨.polynomial 0,[47,
    5,
    36],⟨areaIndex (1,4,9),false,(49769/100000)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    1,
    37],⟨areaIndex (1,5,9),false,(150397/250000)⟩⟩,
    .regular ⟨.polynomial 2,[63,
    21,
    51,
    34,
    56],⟨areaIndex (2,4,7),true,(7011/62500)⟩⟩,
    .regular ⟨.polynomial 3,[67,
    51,
    66,
    56,
    61],⟨areaIndex (1,2,8),true,(149693/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    15,
    42,
    36,
    24],⟨areaIndex (1,3,7),true,(52909/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    41,
    28,
    48],⟨areaIndex (2,8,9),true,(1283/10000)⟩⟩,
    .regular ⟨.polynomial 6,[58,
    16,
    48,
    22,
    5],⟨areaIndex (3,5,9),true,(108593/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[55,
    19,
    46,
    25,
    14],⟨areaIndex (1,3,8),true,(75711/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(75711/500000)⟩,
    ⟨areaIndex (3,5,9),true,(108593/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(1283/10000)⟩,
    ⟨areaIndex (1,3,7),true,(52909/500000)⟩,
    ⟨areaIndex (1,2,8),true,(149693/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(7011/62500)⟩,
    ⟨areaIndex (1,5,9),false,(150397/250000)⟩,
    ⟨areaIndex (1,4,9),false,(49769/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[67,
    13,
    56,
    24,
    25],⟨areaIndex (1,4,9),true,(195373/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    14,
    45,
    27,
    56],⟨areaIndex (3,8,9),true,(59429/500000)⟩⟩,
    .regular ⟨.polynomial 10,[60,
    16,
    59,
    20,
    9],⟨areaIndex (4,5,7),true,(9797/100000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    51,
    2,
    52,
    46],⟨areaIndex (1,4,6),true,(151149/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[53,
    15,
    52,
    16,
    57],⟨areaIndex (6,8,9),true,(115879/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[51,
    13,
    49,
    14,
    11],⟨areaIndex (7,8,9),true,(137251/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    26,
    46,
    32,
    44],⟨areaIndex (3,4,7),true,(68919/500000)⟩⟩,
    .regular ⟨.polynomial 15,[48,
    27,
    47,
    30,
    45],⟨areaIndex (3,5,7),true,(144891/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7),true,(144891/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68919/500000)⟩,
    ⟨areaIndex (7,8,9),true,(137251/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(115879/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(151149/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(9797/100000)⟩,
    ⟨areaIndex (3,8,9),true,(59429/500000)⟩,
    ⟨areaIndex (1,4,9),true,(195373/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [29,
    46] ⟨areaIndex (2,6,8),true,(13701/125000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [77,
    68] ⟨areaIndex (1,2,3),true,(13927/125000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [26,
    35] ⟨areaIndex (3,4,6),true,(31277/200000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [45,
    36] ⟨areaIndex (2,3,4),true,(30877/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    34] ⟨areaIndex (3,5,6),true,(4853/31250)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [44,
    35] ⟨areaIndex (2,3,5),true,(81147/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[104,
    46,
    93,
    103,
    99,
    51,
    15],⟨areaIndex (3,6,9),true,(138363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[105,
    47,
    94,
    104,
    89,
    45,
    25],⟨areaIndex (6,7,8),true,(82627/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(82627/500000)⟩,
    ⟨areaIndex (3,6,9),true,(138363/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(81147/500000)⟩,
    ⟨areaIndex (3,5,6),true,(4853/31250)⟩,
    ⟨areaIndex (2,3,4),true,(30877/200000)⟩,
    ⟨areaIndex (3,4,6),true,(31277/200000)⟩,
    ⟨areaIndex (1,2,3),true,(13927/125000)⟩,
    ⟨areaIndex (2,6,8),true,(13701/125000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[100,
    1,
    91,
    103,
    110,
    6,
    84],⟨areaIndex (1,2,6),true,(16053/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[101,
    2,
    92,
    104,
    108,
    20,
    63],⟨areaIndex (1,6,7),true,(33879/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[99,
    35,
    95,
    100,
    104,
    44,
    38],⟨areaIndex (3,6,8),true,(157231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[89,
    51,
    73,
    2,
    76,
    24,
    16],⟨areaIndex (4,6,7),true,(144691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[90,
    52,
    74,
    3,
    66,
    49,
    29],⟨areaIndex (6,7,9),true,(18241/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[85,
    8,
    75,
    84,
    20,
    45,
    39],⟨areaIndex (4,6,9),true,(27397/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[77,
    35,
    66,
    21,
    91,
    27,
    52],⟨areaIndex (2,7,9),true,(99483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[74,
    35,
    72,
    77,
    13,
    9,
    62],⟨areaIndex (2,3,6),true,(3317/31250)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6),true,(3317/31250)⟩,
    ⟨areaIndex (2,7,9),true,(99483/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(27397/250000)⟩,
    ⟨areaIndex (6,7,9),true,(18241/125000)⟩,
    ⟨areaIndex (4,6,7),true,(144691/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157231/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33879/250000)⟩,
    ⟨areaIndex (1,2,6),true,(16053/125000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[75,
    32,
    68,
    74,
    14,
    10,
    63],⟨areaIndex (2,3,9),true,(57853/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[76,
    33,
    69,
    75,
    90,
    47],⟨areaIndex (3,5,9),false,(62771/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[77,
    34,
    70,
    76,
    29,
    18,
    46],⟨areaIndex (3,7,9),true,(13739/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[72,
    6,
    75,
    9,
    85,
    24,
    45],⟨areaIndex (4,5,6),true,(93609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[53,
    41,
    26,
    52,
    116,
    111,
    106],⟨areaIndex (0,5,9),true,(202477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[54,
    42,
    27,
    53,
    94,
    87,
    81],⟨areaIndex (1,5,9),true,(64203/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[55,
    43,
    28,
    54,
    30,
    85],⟨areaIndex (1,8,9),false,(546453/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[56,
    44,
    29,
    55,
    17,
    67,
    62],⟨areaIndex (2,5,9),true,(19527/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9),true,(19527/125000)⟩,
    ⟨areaIndex (1,8,9),false,(546453/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64203/250000)⟩,
    ⟨areaIndex (0,5,9),true,(202477/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93609/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(13739/125000)⟩,
    ⟨areaIndex (3,5,9),false,(62771/200000)⟩,
    ⟨areaIndex (2,3,9),true,(57853/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[57,
    45,
    30,
    56,
    8,
    67,
    23],⟨areaIndex (2,6,9),true,(24579/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[58,
    46,
    31,
    57,
    20,
    5,
    45],⟨areaIndex (5,6,9),true,(2382/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[59,
    47,
    32,
    58,
    26,
    31,
    44],⟨areaIndex (5,7,9),true,(79129/500000)⟩⟩,
    .regular ⟨.polynomial 22,[114,
    122,
    22],⟨areaIndex (0,3,5),true,(102551/250000)⟩⟩,
    .regular ⟨.polynomial 23,[123,
    112,
    17],⟨areaIndex (0,3,8),true,(343231/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[124,
    112,
    22],⟨areaIndex (0,3,9),true,(324363/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[111,
    9,
    46],⟨areaIndex (0,5,8),true,(388477/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[116,
    115,
    23],⟨areaIndex (0,7,8),true,(175627/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,7,8),true,(175627/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388477/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324363/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343231/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(102551/250000)⟩,
    ⟨areaIndex (5,7,9),true,(79129/500000)⟩,
    ⟨areaIndex (5,6,9),true,(2382/15625)⟩,
    ⟨areaIndex (2,6,9),true,(24579/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 27,[36,
    23,
    75],⟨areaIndex (1,2,4),true,(372573/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[24,
    89,
    8],⟨areaIndex (1,2,9),true,(15987/50000)⟩⟩,
    .regular ⟨.polynomial 29,[38,
    105,
    31],⟨areaIndex (1,3,4),true,(200267/500000)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    106,
    30],⟨areaIndex (1,3,5),true,(204949/500000)⟩⟩,
    .regular ⟨.polynomial 31,[107,
    92,
    29],⟨areaIndex (1,3,9),true,(324363/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    27,
    25],⟨areaIndex (1,4,7),true,(107839/250000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    94,
    25],⟨areaIndex (1,7,9),true,(93611/250000)⟩⟩,
    .regular ⟨.polynomial 34,[96,
    95,
    42],⟨areaIndex (1,8,9),true,(301879/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,8,9),true,(301879/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(93611/250000)⟩,
    ⟨areaIndex (1,4,7),true,(107839/250000)⟩,
    ⟨areaIndex (1,3,9),true,(324363/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(204949/500000)⟩,
    ⟨areaIndex (1,3,4),true,(200267/500000)⟩,
    ⟨areaIndex (1,2,9),true,(15987/50000)⟩,
    ⟨areaIndex (1,2,4),true,(372573/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 35,[50,
    81,
    61],⟨areaIndex (2,4,8),true,(3143/10000)⟩⟩,
    .regular ⟨.polynomial 36,[51,
    17,
    57],⟨areaIndex (2,5,8),true,(94379/250000)⟩⟩,
    .regular ⟨.polynomial 37,[48,
    74,
    63],⟨areaIndex (3,4,8),true,(152429/500000)⟩⟩,
    .regular ⟨.polynomial 38,[49,
    52,
    59],⟨areaIndex (3,5,8),true,(320451/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[65,
    30,
    47],⟨areaIndex (4,6,8),true,(318467/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[61,
    19,
    48],⟨areaIndex (5,6,8),true,(361327/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[62,
    19,
    48],⟨areaIndex (5,7,8),true,(388509/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[110,
    68,
    7],⟨areaIndex (1,4,9),false,(62197/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,4,9),false,(62197/125000)⟩,
    ⟨areaIndex (5,7,8),true,(388509/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361327/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(318467/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(320451/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(152429/500000)⟩,
    ⟨areaIndex (2,5,8),true,(94379/250000)⟩,
    ⟨areaIndex (2,4,8),true,(3143/10000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 1,[107,
    64,
    8],⟨areaIndex (1,5,9),false,(300737/500000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    75,
    28,
    81,
    31],⟨areaIndex (0,4,9),true,(15611/100000)⟩⟩,
    .regular ⟨.polynomial 2,[127,
    51,
    12,
    98,
    120],⟨areaIndex (2,4,7),true,(28051/250000)⟩⟩,
    .regular ⟨.polynomial 3,[49,
    115,
    18,
    59,
    125],⟨areaIndex (1,2,8),true,(14971/100000)⟩⟩,
    .regular ⟨.polynomial 4,[129,
    33,
    13,
    100,
    88],⟨areaIndex (1,3,7),true,(52917/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    69,
    13,
    11,
    112],⟨areaIndex (2,8,9),true,(25671/200000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    80,
    32,
    86,
    6],⟨areaIndex (3,5,9),true,(869/8000)⟩⟩,
    .regular ⟨.polynomial 7,[119,
    83,
    110,
    12,
    78],⟨areaIndex (1,3,8),true,(2366/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,3,8),true,(2366/15625)⟩,
    ⟨areaIndex (3,5,9),true,(869/8000)⟩,
    ⟨areaIndex (2,8,9),true,(25671/200000)⟩,
    ⟨areaIndex (1,3,7),true,(52917/500000)⟩,
    ⟨areaIndex (1,2,8),true,(14971/100000)⟩,
    ⟨areaIndex (2,4,7),true,(28051/250000)⟩,
    ⟨areaIndex (0,4,9),true,(15611/100000)⟩,
    ⟨areaIndex (1,5,9),false,(300737/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 8,[21,
    77,
    120,
    88,
    89],⟨areaIndex (1,4,9),true,(12211/62500)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    78,
    17,
    14,
    120],⟨areaIndex (3,8,9),true,(118899/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[124,
    80,
    20,
    84,
    10],⟨areaIndex (4,5,7),true,(19601/200000)⟩⟩,
    .regular ⟨.polynomial 11,[123,
    115,
    2,
    116,
    36],⟨areaIndex (1,4,6),true,(30233/200000)⟩⟩,
    .regular ⟨.polynomial 43,[120,
    116,
    38,
    117,
    37],⟨areaIndex (1,5,6),true,(161621/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[118,
    35,
    117,
    15,
    122],⟨areaIndex (6,8,9),true,(115907/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    78,
    22,
    35,
    13],⟨areaIndex (7,8,9),true,(68663/500000)⟩⟩,
    .regular ⟨.polynomial 14,[59,
    91,
    111,
    20,
    109],⟨areaIndex (3,4,7),true,(34461/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,7),true,(34461/250000)⟩,
    ⟨areaIndex (7,8,9),true,(68663/500000)⟩,
    ⟨areaIndex (6,8,9),true,(115907/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161621/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(30233/200000)⟩,
    ⟨areaIndex (4,5,7),true,(19601/200000)⟩,
    ⟨areaIndex (3,8,9),true,(118899/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(12211/62500)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 15,[58,
    92,
    112,
    20,
    110],⟨areaIndex (3,5,7),true,(72449/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [54,
    111] ⟨areaIndex (2,6,8),true,(109609/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    133] ⟨areaIndex (1,2,3),true,(5571/50000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    44] ⟨areaIndex (1,7,8),true,(43607/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    101] ⟨areaIndex (3,4,6),true,(31289/200000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    102] ⟨areaIndex (2,3,4),true,(77199/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    100] ⟨areaIndex (3,5,6),true,(38837/250000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    101] ⟨areaIndex (2,3,5),true,(40577/250000)⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,5),true,(40577/250000)⟩,
    ⟨areaIndex (3,5,6),true,(38837/250000)⟩,
    ⟨areaIndex (2,3,4),true,(77199/500000)⟩,
    ⟨areaIndex (3,4,6),true,(31289/200000)⟩,
    ⟨areaIndex (1,7,8),true,(43607/250000)⟩,
    ⟨areaIndex (1,2,3),true,(5571/50000)⟩,
    ⟨areaIndex (2,6,8),true,(109609/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(72449/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[170,
    112,
    159,
    169,
    42,
    55,
    17],⟨areaIndex (3,6,9),true,(34597/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[171,
    113,
    160,
    170,
    41,
    111,
    26],⟨areaIndex (6,7,8),true,(165269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[166,
    1,
    157,
    169,
    176,
    7,
    40],⟨areaIndex (1,2,6),true,(64213/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[167,
    2,
    158,
    170,
    174,
    22,
    36],⟨areaIndex (1,6,7),true,(33881/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[165,
    64,
    161,
    166,
    47,
    33,
    104],⟨areaIndex (3,6,8),true,(157247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[155,
    117,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144729/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[156,
    118,
    17,
    3,
    39,
    63,
    51],⟨areaIndex (6,7,9),true,(145959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[151,
    8,
    18,
    150,
    22,
    111,
    105],⟨areaIndex (4,6,9),true,(54797/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,9),true,(54797/500000)⟩,
    ⟨areaIndex (6,7,9),true,(145959/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144729/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157247/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33881/250000)⟩,
    ⟨areaIndex (1,2,6),true,(64213/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165269/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(34597/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[143,
    101,
    40,
    23,
    157,
    29,
    118],⟨areaIndex (2,7,9),true,(19899/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[140,
    35,
    138,
    20,
    14,
    9,
    128],⟨areaIndex (2,3,6),true,(106149/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[141,
    98,
    42,
    60,
    15,
    10,
    129],⟨areaIndex (2,3,9),true,(57859/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[142,
    99,
    43,
    61,
    47,
    113],⟨areaIndex (3,5,9),false,(313787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[143,
    100,
    44,
    62,
    31,
    19,
    112],⟨areaIndex (3,7,9),true,(54961/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[138,
    6,
    141,
    9,
    151,
    26,
    111],⟨areaIndex (4,5,6),true,(46807/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    24,
    142,
    143,
    187,
    174,
    36],⟨areaIndex (0,4,6),true,(146129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    25,
    143,
    144,
    187,
    56,
    66],⟨areaIndex (0,5,6),true,(80959/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6),true,(80959/500000)⟩,
    ⟨areaIndex (0,4,6),true,(146129/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46807/500000)⟩,
    ⟨areaIndex (3,7,9),true,(54961/500000)⟩,
    ⟨areaIndex (3,5,9),false,(313787/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57859/500000)⟩,
    ⟨areaIndex (2,3,6),true,(106149/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(19899/200000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[121,
    109,
    30,
    120,
    60,
    179,
    57],⟨areaIndex (0,5,9),true,(202479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[122,
    110,
    31,
    121,
    53,
    155,
    149],⟨areaIndex (1,5,9),true,(256813/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[123,
    111,
    32,
    122,
    18,
    134,
    48],⟨areaIndex (2,5,9),true,(2441/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[124,
    112,
    33,
    123,
    9,
    134,
    25],⟨areaIndex (2,6,9),true,(98317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[125,
    113,
    34,
    124,
    21,
    6,
    46],⟨areaIndex (5,6,9),true,(76241/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[126,
    114,
    35,
    125,
    28,
    34,
    46],⟨areaIndex (5,7,9),true,(79147/500000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    189,
    23],⟨areaIndex (0,3,5),true,(205133/500000)⟩⟩,
    .regular ⟨.polynomial 23,[190,
    179,
    18],⟨areaIndex (0,3,8),true,(343247/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,8),true,(343247/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(205133/500000)⟩,
    ⟨areaIndex (5,7,9),true,(79147/500000)⟩,
    ⟨areaIndex (5,6,9),true,(76241/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98317/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(2441/15625)⟩,
    ⟨areaIndex (1,5,9),true,(256813/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(202479/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 24,[191,
    179,
    23],⟨areaIndex (0,3,9),true,(81097/250000)⟩⟩,
    .regular ⟨.polynomial 45,[178,
    47,
    118],⟨areaIndex (0,4,8),true,(34211/100000)⟩⟩,
    .regular ⟨.polynomial 25,[179,
    9,
    114],⟨areaIndex (0,5,8),true,(388479/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[184,
    183,
    25],⟨areaIndex (0,7,8),true,(351269/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    25,
    143],⟨areaIndex (1,2,4),true,(372591/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[26,
    157,
    9],⟨areaIndex (1,2,9),true,(319743/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[42,
    173,
    33],⟨areaIndex (1,3,4),true,(40061/100000)⟩⟩,
    .regular ⟨.polynomial 30,[42,
    174,
    32],⟨areaIndex (1,3,5),true,(409969/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,3,5),true,(409969/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(40061/100000)⟩,
    ⟨areaIndex (1,2,9),true,(319743/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372591/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351269/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388479/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(34211/100000)⟩,
    ⟨areaIndex (0,3,9),true,(81097/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 31,[175,
    160,
    31],⟨areaIndex (1,3,9),true,(81097/250000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    29,
    27],⟨areaIndex (1,4,7),true,(215709/500000)⟩⟩,
    .regular ⟨.polynomial 33,[30,
    162,
    27],⟨areaIndex (1,7,9),true,(374483/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[164,
    163,
    45],⟨areaIndex (1,8,9),true,(301907/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[54,
    149,
    129],⟨areaIndex (2,4,8),true,(62871/200000)⟩⟩,
    .regular ⟨.polynomial 36,[55,
    18,
    125],⟨areaIndex (2,5,8),true,(377579/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[52,
    142,
    131],⟨areaIndex (3,4,8),true,(304899/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[53,
    56,
    127],⟨areaIndex (3,5,8),true,(80131/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,8),true,(80131/250000)⟩,
    ⟨areaIndex (3,4,8),true,(304899/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377579/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(62871/200000)⟩,
    ⟨areaIndex (1,8,9),true,(301907/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374483/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(215709/500000)⟩,
    ⟨areaIndex (1,3,9),true,(81097/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 39,[133,
    32,
    50],⟨areaIndex (4,6,8),true,(318501/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[129,
    20,
    51],⟨areaIndex (5,6,8),true,(361389/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[130,
    20,
    51],⟨areaIndex (5,7,8),true,(19431/50000)⟩⟩,
    .regular ⟨.polynomial 0,[178,
    136,
    7],⟨areaIndex (1,4,9),false,(124387/250000)⟩⟩,
    .regular ⟨.polynomial 1,[175,
    132,
    8],⟨areaIndex (1,5,9),false,(300723/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    143,
    28,
    149,
    33],⟨areaIndex (0,4,9),true,(19519/125000)⟩⟩,
    .regular ⟨.polynomial 2,[195,
    54,
    12,
    166,
    188],⟨areaIndex (2,4,7),true,(56109/500000)⟩⟩,
    .regular ⟨.polynomial 3,[52,
    183,
    18,
    63,
    193],⟨areaIndex (1,2,8),true,(149717/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,2,8),true,(149717/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(56109/500000)⟩,
    ⟨areaIndex (0,4,9),true,(19519/125000)⟩,
    ⟨areaIndex (1,5,9),false,(300723/500000)⟩,
    ⟨areaIndex (1,4,9),false,(124387/250000)⟩,
    ⟨areaIndex (5,7,8),true,(19431/50000)⟩,
    ⟨areaIndex (5,6,8),true,(361389/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(318501/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 4,[197,
    35,
    13,
    168,
    156],⟨areaIndex (1,3,7),true,(21169/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    137,
    13,
    11,
    180],⟨areaIndex (2,8,9),true,(25677/200000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    148,
    32,
    154,
    6],⟨areaIndex (3,5,9),true,(27159/250000)⟩⟩,
    .regular ⟨.polynomial 7,[187,
    151,
    55,
    12,
    146],⟨areaIndex (1,3,8),true,(18931/125000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    145,
    188,
    156,
    157],⟨areaIndex (1,4,9),true,(195389/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    146,
    17,
    14,
    188],⟨areaIndex (3,8,9),true,(4757/40000)⟩⟩,
    .regular ⟨.polynomial 10,[192,
    148,
    20,
    152,
    10],⟨areaIndex (4,5,7),true,(49011/500000)⟩⟩,
    .regular ⟨.polynomial 11,[191,
    183,
    2,
    184,
    104],⟨areaIndex (1,4,6),true,(2362/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,4,6),true,(2362/15625)⟩,
    ⟨areaIndex (4,5,7),true,(49011/500000)⟩,
    ⟨areaIndex (3,8,9),true,(4757/40000)⟩,
    ⟨areaIndex (1,4,9),true,(195389/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(18931/125000)⟩,
    ⟨areaIndex (3,5,9),true,(27159/250000)⟩,
    ⟨areaIndex (2,8,9),true,(25677/200000)⟩,
    ⟨areaIndex (1,3,7),true,(21169/200000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 12,[185,
    35,
    184,
    14,
    189],⟨areaIndex (6,8,9),true,(115929/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[22,
    145,
    21,
    35,
    12],⟨areaIndex (7,8,9),true,(137363/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[60,
    158,
    178,
    19,
    176],⟨areaIndex (3,4,7),true,(6893/50000)⟩⟩,
    .regular ⟨.polynomial 15,[59,
    159,
    179,
    19,
    177],⟨areaIndex (3,5,7),true,(36231/250000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    178] ⟨areaIndex (2,6,8),true,(109621/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    200] ⟨areaIndex (1,2,3),true,(111421/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    111] ⟨areaIndex (1,7,8),true,(87223/500000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    168] ⟨areaIndex (3,4,6),true,(78231/500000)⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,6),true,(78231/500000)⟩,
    ⟨areaIndex (1,7,8),true,(87223/500000)⟩,
    ⟨areaIndex (1,2,3),true,(111421/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(109621/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(36231/250000)⟩,
    ⟨areaIndex (3,4,7),true,(6893/50000)⟩,
    ⟨areaIndex (7,8,9),true,(137363/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(115929/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    169] ⟨areaIndex (2,3,4),true,(6177/40000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    167] ⟨areaIndex (3,5,6),true,(1243/8000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    168] ⟨areaIndex (2,3,5),true,(32467/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[237,
    179,
    51,
    236,
    42,
    56,
    16],⟨areaIndex (3,6,9),true,(138401/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[238,
    180,
    52,
    237,
    40,
    178,
    25],⟨areaIndex (6,7,8),true,(33057/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[233,
    1,
    224,
    236,
    240,
    20,
    34],⟨areaIndex (1,6,7),true,(135531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[231,
    64,
    227,
    55,
    46,
    31,
    170],⟨areaIndex (3,6,8),true,(31453/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[221,
    183,
    82,
    68,
    37,
    24,
    16],⟨areaIndex (4,6,7),true,(144751/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,7),true,(144751/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31453/200000)⟩,
    ⟨areaIndex (1,6,7),true,(135531/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(33057/200000)⟩,
    ⟨areaIndex (3,6,9),true,(138401/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(32467/200000)⟩,
    ⟨areaIndex (3,5,6),true,(1243/8000)⟩,
    ⟨areaIndex (2,3,4),true,(6177/40000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[222,
    184,
    83,
    69,
    37,
    63,
    50],⟨areaIndex (6,7,9),true,(145979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[217,
    7,
    84,
    216,
    20,
    177,
    171],⟨areaIndex (4,6,9),true,(109599/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[209,
    167,
    38,
    21,
    223,
    27,
    184],⟨areaIndex (2,7,9),true,(99501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[206,
    33,
    204,
    86,
    13,
    8,
    194],⟨areaIndex (2,3,6),true,(106153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[207,
    164,
    40,
    58,
    14,
    9,
    195],⟨areaIndex (2,3,9),true,(7233/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[208,
    165,
    41,
    59,
    45,
    179],⟨areaIndex (3,5,9),false,(78441/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[209,
    166,
    42,
    60,
    29,
    18,
    178],⟨areaIndex (3,7,9),true,(27483/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[204,
    6,
    207,
    9,
    217,
    24,
    177],⟨areaIndex (4,5,6),true,(5851/62500)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (4,5,6),true,(5851/62500)⟩,
    ⟨areaIndex (3,7,9),true,(27483/250000)⟩,
    ⟨areaIndex (3,5,9),false,(78441/250000)⟩,
    ⟨areaIndex (2,3,9),true,(7233/62500)⟩,
    ⟨areaIndex (2,3,6),true,(106153/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99501/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109599/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145979/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[129,
    23,
    208,
    209,
    253,
    54,
    34],⟨areaIndex (0,4,6),true,(146143/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[130,
    24,
    209,
    210,
    253,
    54,
    64],⟨areaIndex (0,5,6),true,(161919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[187,
    175,
    28,
    186,
    59,
    245,
    55],⟨areaIndex (0,5,9),true,(202491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[188,
    176,
    29,
    187,
    51,
    221,
    215],⟨areaIndex (1,5,9),true,(10273/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[189,
    177,
    30,
    188,
    32,
    219],⟨areaIndex (1,8,9),false,(546449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[190,
    178,
    31,
    189,
    18,
    201,
    47],⟨areaIndex (2,5,9),true,(1953/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[191,
    179,
    32,
    190,
    10,
    201,
    25],⟨areaIndex (2,6,9),true,(1229/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[192,
    180,
    33,
    191,
    21,
    7,
    45],⟨areaIndex (5,6,9),true,(152499/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,6,9),true,(152499/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(1229/12500)⟩,
    ⟨areaIndex (2,5,9),true,(1953/12500)⟩,
    ⟨areaIndex (1,8,9),false,(546449/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(10273/40000)⟩,
    ⟨areaIndex (0,5,9),true,(202491/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161919/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146143/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[193,
    181,
    34,
    192,
    28,
    33,
    45],⟨areaIndex (5,7,9),true,(158329/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    256,
    23],⟨areaIndex (0,3,5),true,(205147/500000)⟩⟩,
    .regular ⟨.polynomial 23,[257,
    246,
    19],⟨areaIndex (0,3,8),true,(68653/200000)⟩⟩,
    .regular ⟨.polynomial 24,[258,
    246,
    23],⟨areaIndex (0,3,9),true,(324401/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[245,
    46,
    185],⟨areaIndex (0,4,8),true,(42769/125000)⟩⟩,
    .regular ⟨.polynomial 25,[246,
    10,
    181],⟨areaIndex (0,5,8),true,(388491/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[251,
    250,
    25],⟨areaIndex (0,7,8),true,(70257/200000)⟩⟩,
    .regular ⟨.polynomial 27,[39,
    92,
    210],⟨areaIndex (1,2,4),true,(186297/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,2,4),true,(186297/500000)⟩,
    ⟨areaIndex (0,7,8),true,(70257/200000)⟩,
    ⟨areaIndex (0,5,8),true,(388491/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(42769/125000)⟩,
    ⟨areaIndex (0,3,9),true,(324401/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68653/200000)⟩,
    ⟨areaIndex (0,3,5),true,(205147/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158329/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 28,[93,
    224,
    9],⟨areaIndex (1,2,9),true,(159873/500000)⟩⟩,
    .regular ⟨.polynomial 29,[41,
    240,
    33],⟨areaIndex (1,3,4),true,(40063/100000)⟩⟩,
    .regular ⟨.polynomial 30,[109,
    241,
    32],⟨areaIndex (1,3,5),true,(102499/250000)⟩⟩,
    .regular ⟨.polynomial 31,[242,
    227,
    31],⟨areaIndex (1,3,9),true,(324401/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[44,
    30,
    28],⟨areaIndex (1,4,7),true,(8629/20000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    229,
    28],⟨areaIndex (1,7,9),true,(37451/100000)⟩⟩,
    .regular ⟨.polynomial 34,[231,
    230,
    45],⟨areaIndex (1,8,9),true,(301929/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    216,
    196],⟨areaIndex (2,4,8),true,(62877/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,8),true,(62877/200000)⟩,
    ⟨areaIndex (1,8,9),true,(301929/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(37451/100000)⟩,
    ⟨areaIndex (1,4,7),true,(8629/20000)⟩,
    ⟨areaIndex (1,3,9),true,(324401/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(102499/250000)⟩,
    ⟨areaIndex (1,3,4),true,(40063/100000)⟩,
    ⟨areaIndex (1,2,9),true,(159873/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 36,[54,
    18,
    192],⟨areaIndex (2,5,8),true,(3021/8000)⟩⟩,
    .regular ⟨.polynomial 37,[51,
    209,
    198],⟨areaIndex (3,4,8),true,(12197/40000)⟩⟩,
    .regular ⟨.polynomial 38,[52,
    55,
    194],⟨areaIndex (3,5,8),true,(320561/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[200,
    33,
    50],⟨areaIndex (4,6,8),true,(4977/15625)⟩⟩,
    .regular ⟨.polynomial 40,[196,
    20,
    51],⟨areaIndex (5,6,8),true,(90357/250000)⟩⟩,
    .regular ⟨.polynomial 41,[197,
    20,
    51],⟨areaIndex (5,7,8),true,(97173/250000)⟩⟩,
    .regular ⟨.polynomial 0,[245,
    203,
    7],⟨areaIndex (1,4,9),false,(248763/500000)⟩⟩,
    .regular ⟨.polynomial 1,[242,
    199,
    8],⟨areaIndex (1,5,9),false,(37589/62500)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,5,9),false,(37589/62500)⟩,
    ⟨areaIndex (1,4,9),false,(248763/500000)⟩,
    ⟨areaIndex (5,7,8),true,(97173/250000)⟩,
    ⟨areaIndex (5,6,8),true,(90357/250000)⟩,
    ⟨areaIndex (4,6,8),true,(4977/15625)⟩,
    ⟨areaIndex (3,5,8),true,(320561/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(12197/40000)⟩,
    ⟨areaIndex (2,5,8),true,(3021/8000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 42,[20,
    210,
    29,
    216,
    34],⟨areaIndex (0,4,9),true,(156171/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[262,
    54,
    12,
    233,
    255],⟨areaIndex (2,4,7),true,(112227/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[52,
    250,
    18,
    62,
    260],⟨areaIndex (1,2,8),true,(149729/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[264,
    36,
    13,
    235,
    223],⟨areaIndex (1,3,7),true,(105853/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    204,
    13,
    11,
    247],⟨areaIndex (2,8,9),true,(128409/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    215,
    33,
    221,
    6],⟨areaIndex (3,5,9),true,(21729/200000)⟩⟩,
    .regular ⟨.polynomial 7,[254,
    218,
    55,
    12,
    213],⟨areaIndex (1,3,8),true,(151461/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    212,
    255,
    223,
    224],⟨areaIndex (1,4,9),true,(195393/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,4,9),true,(195393/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151461/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(21729/200000)⟩,
    ⟨areaIndex (2,8,9),true,(128409/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105853/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149729/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112227/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156171/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 9,[1,
    213,
    17,
    14,
    255],⟨areaIndex (3,8,9),true,(118943/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[259,
    215,
    20,
    219,
    10],⟨areaIndex (4,5,7),true,(6127/62500)⟩⟩,
    .regular ⟨.polynomial 11,[258,
    250,
    2,
    251,
    37],⟨areaIndex (1,4,6),true,(151169/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[255,
    251,
    39,
    252,
    38],⟨areaIndex (1,5,6),true,(20203/125000)⟩⟩,
    .regular ⟨.polynomial 12,[253,
    36,
    252,
    15,
    257],⟨areaIndex (6,8,9),true,(57971/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    213,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(34349/250000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    226,
    246,
    20,
    244],⟨areaIndex (3,4,7),true,(34469/250000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    227,
    247,
    20,
    245],⟨areaIndex (3,5,7),true,(144943/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,7),true,(144943/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(34469/250000)⟩,
    ⟨areaIndex (7,8,9),true,(34349/250000)⟩,
    ⟨areaIndex (6,8,9),true,(57971/500000)⟩,
    ⟨areaIndex (1,5,6),true,(20203/125000)⟩,
    ⟨areaIndex (1,4,6),true,(151169/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(6127/62500)⟩,
    ⟨areaIndex (3,8,9),true,(118943/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    246] ⟨areaIndex (2,6,8),true,(109633/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    268] ⟨areaIndex (1,2,3),true,(55711/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(8723/50000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    236] ⟨areaIndex (3,4,6),true,(6259/40000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    237] ⟨areaIndex (2,3,4),true,(3861/25000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    235] ⟨areaIndex (3,5,6),true,(155391/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    236] ⟨areaIndex (2,3,5),true,(32471/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[305,
    247,
    53,
    304,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138411/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,6,9),true,(138411/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(32471/200000)⟩,
    ⟨areaIndex (3,5,6),true,(155391/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(3861/25000)⟩,
    ⟨areaIndex (3,4,6),true,(6259/40000)⟩,
    ⟨areaIndex (1,7,8),true,(8723/50000)⟩,
    ⟨areaIndex (1,2,3),true,(55711/500000)⟩,
    ⟨areaIndex (2,6,8),true,(109633/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[306,
    248,
    54,
    305,
    41,
    246,
    26],⟨areaIndex (6,7,8),true,(10331/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[301,
    1,
    292,
    304,
    311,
    7,
    40],⟨areaIndex (1,2,6),true,(128427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[302,
    2,
    293,
    305,
    309,
    22,
    36],⟨areaIndex (1,6,7),true,(8471/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[300,
    67,
    296,
    58,
    48,
    33,
    239],⟨areaIndex (3,6,8),true,(157277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[290,
    252,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(36191/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[291,
    253,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(145993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[286,
    8,
    18,
    285,
    22,
    246,
    240],⟨areaIndex (4,6,9),true,(109601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[278,
    236,
    40,
    23,
    292,
    29,
    253],⟨areaIndex (2,7,9),true,(6219/62500)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,7,9),true,(6219/62500)⟩,
    ⟨areaIndex (4,6,9),true,(109601/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145993/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36191/250000)⟩,
    ⟨areaIndex (3,6,8),true,(157277/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(8471/62500)⟩,
    ⟨areaIndex (1,2,6),true,(128427/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(10331/62500)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[275,
    35,
    273,
    20,
    14,
    9,
    263],⟨areaIndex (2,3,6),true,(26539/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[276,
    233,
    42,
    61,
    15,
    10,
    264],⟨areaIndex (2,3,9),true,(14467/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[277,
    234,
    43,
    62,
    47,
    248],⟨areaIndex (3,5,9),false,(313749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[278,
    235,
    44,
    63,
    31,
    19,
    247],⟨areaIndex (3,7,9),true,(5497/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[273,
    6,
    276,
    9,
    286,
    26,
    246],⟨areaIndex (4,5,6),true,(93617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    277,
    278,
    322,
    56,
    36],⟨areaIndex (0,4,6),true,(73077/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    278,
    279,
    322,
    56,
    67],⟨areaIndex (0,5,6),true,(161923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[256,
    244,
    30,
    255,
    61,
    314,
    57],⟨areaIndex (0,5,9),true,(101249/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,9),true,(101249/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161923/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(73077/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93617/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(5497/50000)⟩,
    ⟨areaIndex (3,5,9),false,(313749/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(14467/125000)⟩,
    ⟨areaIndex (2,3,6),true,(26539/250000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[257,
    245,
    31,
    256,
    53,
    290,
    284],⟨areaIndex (1,5,9),true,(25683/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[258,
    246,
    32,
    257,
    34,
    288],⟨areaIndex (1,8,9),false,(273223/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[259,
    247,
    33,
    258,
    19,
    270,
    49],⟨areaIndex (2,5,9),true,(39063/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[260,
    248,
    34,
    259,
    10,
    270,
    26],⟨areaIndex (2,6,9),true,(49161/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[261,
    249,
    35,
    260,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(15251/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[262,
    250,
    36,
    261,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(9897/62500)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    325,
    24],⟨areaIndex (0,3,5),true,(205157/500000)⟩⟩,
    .regular ⟨.polynomial 23,[326,
    315,
    19],⟨areaIndex (0,3,8),true,(343277/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,8),true,(343277/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(205157/500000)⟩,
    ⟨areaIndex (5,7,9),true,(9897/62500)⟩,
    ⟨areaIndex (5,6,9),true,(15251/100000)⟩,
    ⟨areaIndex (2,6,9),true,(49161/500000)⟩,
    ⟨areaIndex (2,5,9),true,(39063/250000)⟩,
    ⟨areaIndex (1,8,9),false,(273223/500000)⟩,
    ⟨areaIndex (1,5,9),true,(25683/100000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 24,[327,
    315,
    24],⟨areaIndex (0,3,9),true,(324411/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[314,
    48,
    254],⟨areaIndex (0,4,8),true,(342171/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[315,
    10,
    250],⟨areaIndex (0,5,8),true,(194249/500000)⟩⟩,
    .regular ⟨.polynomial 26,[320,
    319,
    26],⟨areaIndex (0,7,8),true,(5489/15625)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    279],⟨areaIndex (1,2,4),true,(93149/250000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    293,
    9],⟨areaIndex (1,2,9),true,(319749/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    309,
    34],⟨areaIndex (1,3,4),true,(100161/250000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    310,
    33],⟨areaIndex (1,3,5),true,(82003/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,5),true,(82003/200000)⟩,
    ⟨areaIndex (1,3,4),true,(100161/250000)⟩,
    ⟨areaIndex (1,2,9),true,(319749/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(93149/250000)⟩,
    ⟨areaIndex (0,7,8),true,(5489/15625)⟩,
    ⟨areaIndex (0,5,8),true,(194249/500000)⟩,
    ⟨areaIndex (0,4,8),true,(342171/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324411/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 31,[311,
    296,
    32],⟨areaIndex (1,3,9),true,(324411/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431469/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    298,
    28],⟨areaIndex (1,7,9),true,(374529/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[300,
    299,
    46],⟨areaIndex (1,8,9),true,(150971/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    285,
    265],⟨areaIndex (2,4,8),true,(314409/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    261],⟨areaIndex (2,5,8),true,(377661/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    278,
    267],⟨areaIndex (3,4,8),true,(304943/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    263],⟨areaIndex (3,5,8),true,(80147/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,8),true,(80147/250000)⟩,
    ⟨areaIndex (3,4,8),true,(304943/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377661/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314409/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(150971/500000)⟩,
    ⟨areaIndex (1,7,9),true,(374529/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431469/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324411/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 39,[269,
    33,
    51],⟨areaIndex (4,6,8),true,(318543/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[265,
    20,
    52],⟨areaIndex (5,6,8),true,(90363/250000)⟩⟩,
    .regular ⟨.polynomial 41,[266,
    20,
    52],⟨areaIndex (5,7,8),true,(97187/250000)⟩⟩,
    .regular ⟨.polynomial 0,[314,
    272,
    7],⟨areaIndex (1,4,9),false,(497513/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[311,
    268,
    8],⟨areaIndex (1,5,9),false,(601411/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    279,
    29,
    285,
    34],⟨areaIndex (0,4,9),true,(156183/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[331,
    55,
    12,
    302,
    324],⟨areaIndex (2,4,7),true,(56117/500000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    319,
    18,
    64,
    329],⟨areaIndex (1,2,8),true,(29947/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,2,8),true,(29947/200000)⟩,
    ⟨areaIndex (2,4,7),true,(56117/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156183/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601411/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(497513/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(97187/250000)⟩,
    ⟨areaIndex (5,6,8),true,(90363/250000)⟩,
    ⟨areaIndex (4,6,8),true,(318543/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 4,[333,
    36,
    13,
    304,
    292],⟨areaIndex (1,3,7),true,(105859/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    273,
    13,
    11,
    316],⟨areaIndex (2,8,9),true,(5137/40000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    284,
    33,
    290,
    6],⟨areaIndex (3,5,9),true,(108651/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[323,
    287,
    56,
    12,
    282],⟨areaIndex (1,3,8),true,(15147/100000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    281,
    324,
    292,
    293],⟨areaIndex (1,4,9),true,(39079/200000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    282,
    17,
    14,
    324],⟨areaIndex (3,8,9),true,(59477/500000)⟩⟩,
    .regular ⟨.polynomial 10,[328,
    284,
    20,
    288,
    10],⟨areaIndex (4,5,7),true,(49019/500000)⟩⟩,
    .regular ⟨.polynomial 11,[327,
    319,
    2,
    320,
    37],⟨areaIndex (1,4,6),true,(15117/100000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,4,6),true,(15117/100000)⟩,
    ⟨areaIndex (4,5,7),true,(49019/500000)⟩,
    ⟨areaIndex (3,8,9),true,(59477/500000)⟩,
    ⟨areaIndex (1,4,9),true,(39079/200000)⟩,
    ⟨areaIndex (1,3,8),true,(15147/100000)⟩,
    ⟨areaIndex (3,5,9),true,(108651/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(5137/40000)⟩,
    ⟨areaIndex (1,3,7),true,(105859/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 43,[324,
    320,
    39,
    321,
    38],⟨areaIndex (1,5,6),true,(80813/500000)⟩⟩,
    .regular ⟨.polynomial 12,[322,
    36,
    321,
    15,
    326],⟨areaIndex (6,8,9),true,(2319/20000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    282,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(137417/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    295,
    315,
    20,
    313],⟨areaIndex (3,4,7),true,(68943/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    296,
    316,
    20,
    314],⟨areaIndex (3,5,7),true,(72479/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    315] ⟨areaIndex (2,6,8),true,(54821/500000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    337] ⟨areaIndex (1,2,3),true,(111423/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(17447/100000)⟩]
def state35 : List Endpoint := [⟨areaIndex (1,7,8),true,(17447/100000)⟩,
    ⟨areaIndex (1,2,3),true,(111423/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(54821/500000)⟩,
    ⟨areaIndex (3,5,7),true,(72479/500000)⟩,
    ⟨areaIndex (3,4,7),true,(68943/500000)⟩,
    ⟨areaIndex (7,8,9),true,(137417/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(2319/20000)⟩,
    ⟨areaIndex (1,5,6),true,(80813/500000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    305] ⟨areaIndex (3,4,6),true,(78241/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    306] ⟨areaIndex (2,3,4),true,(38613/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    304] ⟨areaIndex (3,5,6),true,(77701/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    305] ⟨areaIndex (2,3,5),true,(16237/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[374,
    316,
    53,
    373,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(69209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[375,
    317,
    54,
    374,
    41,
    315,
    26],⟨areaIndex (6,7,8),true,(33061/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[370,
    1,
    361,
    373,
    380,
    7,
    40],⟨areaIndex (1,2,6),true,(32107/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[371,
    2,
    362,
    374,
    378,
    22,
    36],⟨areaIndex (1,6,7),true,(135539/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,6,7),true,(135539/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32107/250000)⟩,
    ⟨areaIndex (6,7,8),true,(33061/200000)⟩,
    ⟨areaIndex (3,6,9),true,(69209/500000)⟩,
    ⟨areaIndex (2,3,5),true,(16237/100000)⟩,
    ⟨areaIndex (3,5,6),true,(77701/500000)⟩,
    ⟨areaIndex (2,3,4),true,(38613/250000)⟩,
    ⟨areaIndex (3,4,6),true,(78241/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[369,
    67,
    365,
    58,
    48,
    33,
    308],⟨areaIndex (3,6,8),true,(31457/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[359,
    321,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(36193/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[360,
    322,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(146001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[355,
    8,
    18,
    354,
    22,
    315,
    309],⟨areaIndex (4,6,9),true,(109603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[347,
    305,
    40,
    23,
    361,
    29,
    322],⟨areaIndex (2,7,9),true,(99507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[344,
    35,
    342,
    20,
    14,
    9,
    332],⟨areaIndex (2,3,6),true,(53079/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[345,
    302,
    42,
    61,
    15,
    10,
    333],⟨areaIndex (2,3,9),true,(57871/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[346,
    303,
    43,
    62,
    47,
    317],⟨areaIndex (3,5,9),false,(15687/50000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,5,9),false,(15687/50000)⟩,
    ⟨areaIndex (2,3,9),true,(57871/500000)⟩,
    ⟨areaIndex (2,3,6),true,(53079/500000)⟩,
    ⟨areaIndex (2,7,9),true,(99507/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109603/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(146001/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36193/250000)⟩,
    ⟨areaIndex (3,6,8),true,(31457/200000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[347,
    304,
    44,
    63,
    31,
    19,
    316],⟨areaIndex (3,7,9),true,(54973/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[342,
    6,
    345,
    9,
    355,
    26,
    315],⟨areaIndex (4,5,6),true,(46809/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    346,
    347,
    391,
    56,
    36],⟨areaIndex (0,4,6),true,(146159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    347,
    348,
    391,
    56,
    67],⟨areaIndex (0,5,6),true,(80963/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[325,
    313,
    30,
    324,
    61,
    383,
    57],⟨areaIndex (0,5,9),true,(202503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[326,
    314,
    31,
    325,
    53,
    359,
    353],⟨areaIndex (1,5,9),true,(128417/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[327,
    315,
    32,
    326,
    34,
    357],⟨areaIndex (1,8,9),false,(109289/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[328,
    316,
    33,
    327,
    19,
    339,
    49],⟨areaIndex (2,5,9),true,(156261/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,9),true,(156261/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(109289/200000)⟩,
    ⟨areaIndex (1,5,9),true,(128417/500000)⟩,
    ⟨areaIndex (0,5,9),true,(202503/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80963/500000)⟩,
    ⟨areaIndex (0,4,6),true,(146159/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46809/500000)⟩,
    ⟨areaIndex (3,7,9),true,(54973/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[329,
    317,
    34,
    328,
    10,
    339,
    26],⟨areaIndex (2,6,9),true,(24581/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[330,
    318,
    35,
    329,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(152517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[331,
    319,
    36,
    330,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(4949/31250)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    394,
    24],⟨areaIndex (0,3,5),true,(51291/125000)⟩⟩,
    .regular ⟨.polynomial 23,[395,
    384,
    19],⟨areaIndex (0,3,8),true,(68657/200000)⟩⟩,
    .regular ⟨.polynomial 24,[396,
    384,
    24],⟨areaIndex (0,3,9),true,(162209/500000)⟩⟩,
    .regular ⟨.polynomial 45,[383,
    48,
    323],⟨areaIndex (0,4,8),true,(342183/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[384,
    10,
    319],⟨areaIndex (0,5,8),true,(388503/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,8),true,(388503/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(342183/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(162209/500000)⟩,
    ⟨areaIndex (0,3,8),true,(68657/200000)⟩,
    ⟨areaIndex (0,3,5),true,(51291/125000)⟩,
    ⟨areaIndex (5,7,9),true,(4949/31250)⟩,
    ⟨areaIndex (5,6,9),true,(152517/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(24581/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 26,[389,
    388,
    26],⟨areaIndex (0,7,8),true,(70261/200000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    348],⟨areaIndex (1,2,4),true,(186299/500000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    362,
    9],⟨areaIndex (1,2,9),true,(39969/125000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    378,
    34],⟨areaIndex (1,3,4),true,(100163/250000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    379,
    33],⟨areaIndex (1,3,5),true,(102507/250000)⟩⟩,
    .regular ⟨.polynomial 31,[380,
    365,
    32],⟨areaIndex (1,3,9),true,(162209/500000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431481/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    367,
    28],⟨areaIndex (1,7,9),true,(18727/50000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,7,9),true,(18727/50000)⟩,
    ⟨areaIndex (1,4,7),true,(431481/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(162209/500000)⟩,
    ⟨areaIndex (1,3,5),true,(102507/250000)⟩,
    ⟨areaIndex (1,3,4),true,(100163/250000)⟩,
    ⟨areaIndex (1,2,9),true,(39969/125000)⟩,
    ⟨areaIndex (1,2,4),true,(186299/500000)⟩,
    ⟨areaIndex (0,7,8),true,(70261/200000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 34,[369,
    368,
    46],⟨areaIndex (1,8,9),true,(6039/20000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    354,
    334],⟨areaIndex (2,4,8),true,(12577/40000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    330],⟨areaIndex (2,5,8),true,(188843/500000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    347,
    336],⟨areaIndex (3,4,8),true,(152477/500000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    332],⟨areaIndex (3,5,8),true,(64121/200000)⟩⟩,
    .regular ⟨.polynomial 39,[338,
    33,
    51],⟨areaIndex (4,6,8),true,(318553/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[334,
    20,
    52],⟨areaIndex (5,6,8),true,(361467/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[335,
    20,
    52],⟨areaIndex (5,7,8),true,(77757/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (5,7,8),true,(77757/200000)⟩,
    ⟨areaIndex (5,6,8),true,(361467/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(318553/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(64121/200000)⟩,
    ⟨areaIndex (3,4,8),true,(152477/500000)⟩,
    ⟨areaIndex (2,5,8),true,(188843/500000)⟩,
    ⟨areaIndex (2,4,8),true,(12577/40000)⟩,
    ⟨areaIndex (1,8,9),true,(6039/20000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 0,[383,
    341,
    7],⟨areaIndex (1,4,9),false,(99501/200000)⟩⟩,
    .regular ⟨.polynomial 1,[380,
    337,
    8],⟨areaIndex (1,5,9),false,(601403/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    348,
    29,
    354,
    34],⟨areaIndex (0,4,9),true,(156191/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[400,
    55,
    12,
    371,
    393],⟨areaIndex (2,4,7),true,(56119/500000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    388,
    18,
    64,
    398],⟨areaIndex (1,2,8),true,(7487/50000)⟩⟩,
    .regular ⟨.polynomial 4,[402,
    36,
    13,
    373,
    361],⟨areaIndex (1,3,7),true,(52931/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    342,
    13,
    11,
    385],⟨areaIndex (2,8,9),true,(32109/250000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    353,
    33,
    359,
    6],⟨areaIndex (3,5,9),true,(21731/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,9),true,(21731/200000)⟩,
    ⟨areaIndex (2,8,9),true,(32109/250000)⟩,
    ⟨areaIndex (1,3,7),true,(52931/500000)⟩,
    ⟨areaIndex (1,2,8),true,(7487/50000)⟩,
    ⟨areaIndex (2,4,7),true,(56119/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156191/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601403/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(99501/200000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 7,[392,
    356,
    56,
    12,
    351],⟨areaIndex (1,3,8),true,(151477/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    350,
    393,
    361,
    362],⟨areaIndex (1,4,9),true,(195397/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    351,
    17,
    14,
    393],⟨areaIndex (3,8,9),true,(118961/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[397,
    353,
    20,
    357,
    10],⟨areaIndex (4,5,7),true,(49021/500000)⟩⟩,
    .regular ⟨.polynomial 11,[396,
    388,
    2,
    389,
    37],⟨areaIndex (1,4,6),true,(151171/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[393,
    389,
    39,
    390,
    38],⟨areaIndex (1,5,6),true,(161627/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[391,
    36,
    390,
    15,
    395],⟨areaIndex (6,8,9),true,(23191/200000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    351,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(137431/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (7,8,9),true,(137431/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(23191/200000)⟩,
    ⟨areaIndex (1,5,6),true,(161627/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(151171/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(49021/500000)⟩,
    ⟨areaIndex (3,8,9),true,(118961/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195397/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151477/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 14,[62,
    364,
    384,
    20,
    382],⟨areaIndex (3,4,7),true,(137893/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    365,
    385,
    20,
    383],⟨areaIndex (3,5,7),true,(144967/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    384] ⟨areaIndex (2,6,8),true,(109647/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    406] ⟨areaIndex (1,2,3),true,(4457/40000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(6979/40000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    374] ⟨areaIndex (3,4,6),true,(156487/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    375] ⟨areaIndex (2,3,4),true,(154459/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    373] ⟨areaIndex (3,5,6),true,(9713/62500)⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,6),true,(9713/62500)⟩,
    ⟨areaIndex (2,3,4),true,(154459/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156487/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(6979/40000)⟩,
    ⟨areaIndex (1,2,3),true,(4457/40000)⟩,
    ⟨areaIndex (2,6,8),true,(109647/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(144967/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(137893/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    374] ⟨areaIndex (2,3,5),true,(162381/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[443,
    385,
    53,
    442,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[444,
    386,
    54,
    443,
    41,
    384,
    26],⟨areaIndex (6,7,8),true,(165311/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[439,
    1,
    430,
    442,
    446,
    21,
    35],⟨areaIndex (1,6,7),true,(135541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[437,
    66,
    433,
    57,
    47,
    32,
    376],⟨areaIndex (3,6,8),true,(15729/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[427,
    389,
    15,
    70,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(144777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[428,
    390,
    16,
    71,
    38,
    65,
    51],⟨areaIndex (6,7,9),true,(18251/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[423,
    7,
    17,
    422,
    21,
    383,
    377],⟨areaIndex (4,6,9),true,(27401/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,6,9),true,(27401/250000)⟩,
    ⟨areaIndex (6,7,9),true,(18251/125000)⟩,
    ⟨areaIndex (4,6,7),true,(144777/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(15729/100000)⟩,
    ⟨areaIndex (1,6,7),true,(135541/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165311/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138423/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162381/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[415,
    373,
    39,
    22,
    429,
    28,
    390],⟨areaIndex (2,7,9),true,(24877/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[412,
    34,
    410,
    19,
    13,
    8,
    400],⟨areaIndex (2,3,6),true,(1327/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[413,
    370,
    41,
    60,
    14,
    9,
    401],⟨areaIndex (2,3,9),true,(57873/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[414,
    371,
    42,
    61,
    46,
    385],⟨areaIndex (3,5,9),false,(156867/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[415,
    372,
    43,
    62,
    30,
    18,
    384],⟨areaIndex (3,7,9),true,(109949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[62,
    22,
    413,
    414,
    458,
    54,
    34],⟨areaIndex (0,4,6),true,(146163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[63,
    23,
    414,
    415,
    458,
    54,
    65],⟨areaIndex (0,5,6),true,(20241/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[392,
    380,
    28,
    391,
    59,
    450,
    55],⟨areaIndex (0,5,9),true,(101253/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,5,9),true,(101253/500000)⟩,
    ⟨areaIndex (0,5,6),true,(20241/125000)⟩,
    ⟨areaIndex (0,4,6),true,(146163/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109949/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(156867/500000)⟩,
    ⟨areaIndex (2,3,9),true,(57873/500000)⟩,
    ⟨areaIndex (2,3,6),true,(1327/12500)⟩,
    ⟨areaIndex (2,7,9),true,(24877/250000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[393,
    381,
    29,
    392,
    51,
    426,
    420],⟨areaIndex (1,5,9),true,(64209/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[394,
    382,
    30,
    393,
    32,
    424],⟨areaIndex (1,8,9),false,(546443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[395,
    383,
    31,
    394,
    17,
    406,
    47],⟨areaIndex (2,5,9),true,(39067/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[396,
    384,
    32,
    395,
    9,
    406,
    24],⟨areaIndex (2,6,9),true,(49163/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[397,
    385,
    33,
    396,
    20,
    74,
    45],⟨areaIndex (5,6,9),true,(152521/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[398,
    386,
    34,
    397,
    27,
    33,
    45],⟨areaIndex (5,7,9),true,(158379/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    461,
    22],⟨areaIndex (0,3,5),true,(12823/31250)⟩⟩,
    .regular ⟨.polynomial 23,[462,
    451,
    18],⟨areaIndex (0,3,8),true,(34329/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,8),true,(34329/100000)⟩,
    ⟨areaIndex (0,3,5),true,(12823/31250)⟩,
    ⟨areaIndex (5,7,9),true,(158379/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152521/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(49163/500000)⟩,
    ⟨areaIndex (2,5,9),true,(39067/250000)⟩,
    ⟨areaIndex (1,8,9),false,(546443/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64209/250000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 24,[463,
    451,
    22],⟨areaIndex (0,3,9),true,(324423/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[450,
    46,
    390],⟨areaIndex (0,4,8),true,(342191/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[451,
    10,
    386],⟨areaIndex (0,5,8),true,(194253/500000)⟩⟩,
    .regular ⟨.polynomial 26,[456,
    455,
    24],⟨areaIndex (0,7,8),true,(351311/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[39,
    93,
    415],⟨areaIndex (1,2,4),true,(372599/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[94,
    429,
    9],⟨areaIndex (1,2,9),true,(159877/500000)⟩⟩,
    .regular ⟨.polynomial 29,[41,
    445,
    32],⟨areaIndex (1,3,4),true,(200329/500000)⟩⟩,
    .regular ⟨.polynomial 30,[41,
    446,
    31],⟨areaIndex (1,3,5),true,(82007/200000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,3,5),true,(82007/200000)⟩,
    ⟨areaIndex (1,3,4),true,(200329/500000)⟩,
    ⟨areaIndex (1,2,9),true,(159877/500000)⟩,
    ⟨areaIndex (1,2,4),true,(372599/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351311/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(194253/500000)⟩,
    ⟨areaIndex (0,4,8),true,(342191/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324423/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 31,[447,
    432,
    30],⟨areaIndex (1,3,9),true,(324423/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[44,
    29,
    27],⟨areaIndex (1,4,7),true,(431489/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[30,
    434,
    27],⟨areaIndex (1,7,9),true,(374549/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[436,
    435,
    44],⟨areaIndex (1,8,9),true,(60391/200000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    421,
    401],⟨areaIndex (2,4,8),true,(78609/250000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    18,
    397],⟨areaIndex (2,5,8),true,(47213/125000)⟩⟩,
    .regular ⟨.polynomial 37,[51,
    414,
    403],⟨areaIndex (3,4,8),true,(304961/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[52,
    55,
    399],⟨areaIndex (3,5,8),true,(40077/125000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,5,8),true,(40077/125000)⟩,
    ⟨areaIndex (3,4,8),true,(304961/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(47213/125000)⟩,
    ⟨areaIndex (2,4,8),true,(78609/250000)⟩,
    ⟨areaIndex (1,8,9),true,(60391/200000)⟩,
    ⟨areaIndex (1,7,9),true,(374549/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431489/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324423/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 39,[405,
    32,
    49],⟨areaIndex (4,6,8),true,(318559/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[401,
    20,
    50],⟨areaIndex (5,6,8),true,(90369/250000)⟩⟩,
    .regular ⟨.polynomial 41,[402,
    20,
    50],⟨areaIndex (5,7,8),true,(38881/100000)⟩⟩,
    .regular ⟨.polynomial 0,[450,
    408,
    7],⟨areaIndex (1,4,9),false,(199/400)⟩⟩,
    .regular ⟨.polynomial 1,[447,
    404,
    8],⟨areaIndex (1,5,9),false,(300699/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    415,
    29,
    421,
    33],⟨areaIndex (0,4,9),true,(156197/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[467,
    53,
    12,
    438,
    460],⟨areaIndex (2,4,7),true,(112241/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[51,
    455,
    18,
    62,
    465],⟨areaIndex (1,2,8),true,(29949/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,2,8),true,(29949/200000)⟩,
    ⟨areaIndex (2,4,7),true,(112241/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156197/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300699/500000)⟩,
    ⟨areaIndex (1,4,9),false,(199/400)⟩,
    ⟨areaIndex (5,7,8),true,(38881/100000)⟩,
    ⟨areaIndex (5,6,8),true,(90369/250000)⟩,
    ⟨areaIndex (4,6,8),true,(318559/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 4,[469,
    35,
    13,
    440,
    428],⟨areaIndex (1,3,7),true,(21173/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    409,
    13,
    11,
    452],⟨areaIndex (2,8,9),true,(32111/250000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    420,
    33,
    426,
    6],⟨areaIndex (3,5,9),true,(108657/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[459,
    423,
    54,
    12,
    418],⟨areaIndex (1,3,8),true,(3787/25000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    417,
    460,
    428,
    429],⟨areaIndex (1,4,9),true,(97699/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    418,
    17,
    14,
    460],⟨areaIndex (3,8,9),true,(59483/500000)⟩⟩,
    .regular ⟨.polynomial 10,[464,
    420,
    20,
    424,
    10],⟨areaIndex (4,5,7),true,(19609/200000)⟩⟩,
    .regular ⟨.polynomial 11,[463,
    455,
    2,
    456,
    37],⟨areaIndex (1,4,6),true,(37793/250000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,4,6),true,(37793/250000)⟩,
    ⟨areaIndex (4,5,7),true,(19609/200000)⟩,
    ⟨areaIndex (3,8,9),true,(59483/500000)⟩,
    ⟨areaIndex (1,4,9),true,(97699/500000)⟩,
    ⟨areaIndex (1,3,8),true,(3787/25000)⟩,
    ⟨areaIndex (3,5,9),true,(108657/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(32111/250000)⟩,
    ⟨areaIndex (1,3,7),true,(21173/200000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 43,[460,
    456,
    39,
    457,
    38],⟨areaIndex (1,5,6),true,(40407/250000)⟩⟩,
    .regular ⟨.polynomial 12,[458,
    36,
    457,
    15,
    462],⟨areaIndex (6,8,9),true,(57979/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    418,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(859/6250)⟩⟩,
    .regular ⟨.polynomial 14,[60,
    431,
    451,
    20,
    449],⟨areaIndex (3,4,7),true,(137897/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[59,
    432,
    452,
    20,
    450],⟨areaIndex (3,5,7),true,(72487/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    451] ⟨areaIndex (2,6,8),true,(109651/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    44] ⟨areaIndex (1,7,8),true,(2181/12500)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    440] ⟨areaIndex (3,4,6),true,(15649/100000)⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,6),true,(15649/100000)⟩,
    ⟨areaIndex (1,7,8),true,(2181/12500)⟩,
    ⟨areaIndex (2,6,8),true,(109651/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(72487/500000)⟩,
    ⟨areaIndex (3,4,7),true,(137897/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(859/6250)⟩,
    ⟨areaIndex (6,8,9),true,(57979/500000)⟩,
    ⟨areaIndex (1,5,6),true,(40407/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    441] ⟨areaIndex (2,3,4),true,(30893/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    439] ⟨areaIndex (3,5,6),true,(38853/250000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    440] ⟨areaIndex (2,3,5),true,(162389/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[509,
    451,
    52,
    508,
    42,
    56,
    16],⟨areaIndex (3,6,9),true,(69213/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[510,
    452,
    53,
    509,
    40,
    450,
    25],⟨areaIndex (6,7,8),true,(33063/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[505,
    1,
    496,
    508,
    515,
    73,
    39],⟨areaIndex (1,2,6),true,(128429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[506,
    2,
    497,
    509,
    513,
    21,
    35],⟨areaIndex (1,6,7),true,(135543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[504,
    65,
    500,
    57,
    47,
    32,
    443],⟨areaIndex (3,6,8),true,(157293/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,6,8),true,(157293/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135543/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128429/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(33063/200000)⟩,
    ⟨areaIndex (3,6,9),true,(69213/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162389/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(38853/250000)⟩,
    ⟨areaIndex (2,3,4),true,(30893/200000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[494,
    456,
    15,
    2,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(144781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[495,
    457,
    16,
    3,
    38,
    64,
    51],⟨areaIndex (6,7,9),true,(36503/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[481,
    439,
    38,
    21,
    495,
    27,
    456],⟨areaIndex (2,7,9),true,(9951/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[478,
    33,
    476,
    18,
    79,
    8,
    466],⟨areaIndex (2,3,6),true,(106161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[479,
    436,
    40,
    59,
    80,
    9,
    467],⟨areaIndex (2,3,9),true,(28937/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[480,
    437,
    41,
    60,
    45,
    451],⟨areaIndex (3,5,9),false,(31373/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[481,
    438,
    42,
    61,
    29,
    17,
    450],⟨areaIndex (3,7,9),true,(1718/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[61,
    21,
    479,
    480,
    524,
    53,
    33],⟨areaIndex (0,4,6),true,(29233/200000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,6),true,(29233/200000)⟩,
    ⟨areaIndex (3,7,9),true,(1718/15625)⟩,
    ⟨areaIndex (3,5,9),false,(31373/100000)⟩,
    ⟨areaIndex (2,3,9),true,(28937/250000)⟩,
    ⟨areaIndex (2,3,6),true,(106161/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(9951/100000)⟩,
    ⟨areaIndex (6,7,9),true,(36503/250000)⟩,
    ⟨areaIndex (4,6,7),true,(144781/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[62,
    22,
    480,
    481,
    524,
    53,
    64],⟨areaIndex (0,5,6),true,(161929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[458,
    446,
    27,
    457,
    58,
    516,
    54],⟨areaIndex (0,5,9),true,(50627/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[459,
    447,
    28,
    458,
    50,
    492,
    486],⟨areaIndex (1,5,9),true,(256837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[460,
    448,
    29,
    459,
    16,
    471,
    45],⟨areaIndex (2,5,9),true,(9767/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[461,
    449,
    30,
    460,
    8,
    471,
    22],⟨areaIndex (2,6,9),true,(98327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[462,
    450,
    31,
    461,
    19,
    139,
    43],⟨areaIndex (5,6,9),true,(152523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[463,
    451,
    32,
    462,
    25,
    31,
    43],⟨areaIndex (5,7,9),true,(158387/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    526,
    21],⟨areaIndex (0,3,5),true,(410341/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,5),true,(410341/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158387/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152523/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98327/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(9767/62500)⟩,
    ⟨areaIndex (1,5,9),true,(256837/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(50627/250000)⟩,
    ⟨areaIndex (0,5,6),true,(161929/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 23,[527,
    516,
    16],⟨areaIndex (0,3,8),true,(343293/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[528,
    516,
    21],⟨areaIndex (0,3,9),true,(162213/500000)⟩⟩,
    .regular ⟨.polynomial 45,[515,
    44,
    455],⟨areaIndex (0,4,8),true,(342197/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[516,
    9,
    451],⟨areaIndex (0,5,8),true,(97127/250000)⟩⟩,
    .regular ⟨.polynomial 26,[521,
    520,
    23],⟨areaIndex (0,7,8),true,(70263/200000)⟩⟩,
    .regular ⟨.polynomial 27,[37,
    23,
    480],⟨areaIndex (1,2,4),true,(372601/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[24,
    494,
    9],⟨areaIndex (1,2,9),true,(79939/250000)⟩⟩,
    .regular ⟨.polynomial 29,[39,
    510,
    31],⟨areaIndex (1,3,4),true,(200331/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,3,4),true,(200331/500000)⟩,
    ⟨areaIndex (1,2,9),true,(79939/250000)⟩,
    ⟨areaIndex (1,2,4),true,(372601/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(70263/200000)⟩,
    ⟨areaIndex (0,5,8),true,(97127/250000)⟩,
    ⟨areaIndex (0,4,8),true,(342197/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(162213/500000)⟩,
    ⟨areaIndex (0,3,8),true,(343293/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 30,[39,
    511,
    30],⟨areaIndex (1,3,5),true,(10251/25000)⟩⟩,
    .regular ⟨.polynomial 31,[512,
    497,
    29],⟨areaIndex (1,3,9),true,(162213/500000)⟩⟩,
    .regular ⟨.polynomial 32,[42,
    27,
    25],⟨areaIndex (1,4,7),true,(53937/125000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    499,
    25],⟨areaIndex (1,7,9),true,(74911/200000)⟩⟩,
    .regular ⟨.polynomial 34,[501,
    500,
    42],⟨areaIndex (1,8,9),true,(150979/500000)⟩⟩,
    .regular ⟨.polynomial 35,[51,
    486,
    466],⟨areaIndex (2,4,8),true,(78611/250000)⟩⟩,
    .regular ⟨.polynomial 36,[52,
    18,
    462],⟨areaIndex (2,5,8),true,(94429/250000)⟩⟩,
    .regular ⟨.polynomial 37,[49,
    479,
    468],⟨areaIndex (3,4,8),true,(152483/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,4,8),true,(152483/500000)⟩,
    ⟨areaIndex (2,5,8),true,(94429/250000)⟩,
    ⟨areaIndex (2,4,8),true,(78611/250000)⟩,
    ⟨areaIndex (1,8,9),true,(150979/500000)⟩,
    ⟨areaIndex (1,7,9),true,(74911/200000)⟩,
    ⟨areaIndex (1,4,7),true,(53937/125000)⟩,
    ⟨areaIndex (1,3,9),true,(162213/500000)⟩,
    ⟨areaIndex (1,3,5),true,(10251/25000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 38,[50,
    53,
    464],⟨areaIndex (3,5,8),true,(320623/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[465,
    19,
    47],⟨areaIndex (5,6,8),true,(361481/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[466,
    19,
    47],⟨areaIndex (5,7,8),true,(388827/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[514,
    472,
    6],⟨areaIndex (1,4,9),false,(497497/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[511,
    468,
    7],⟨areaIndex (1,5,9),false,(120279/200000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    479,
    27,
    485,
    31],⟨areaIndex (0,4,9),true,(781/5000)⟩⟩,
    .regular ⟨.polynomial 2,[531,
    50,
    11,
    502,
    524],⟨areaIndex (2,4,7),true,(28061/250000)⟩⟩,
    .regular ⟨.polynomial 3,[115,
    519,
    17,
    59,
    529],⟨areaIndex (1,2,8),true,(74873/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,2,8),true,(74873/500000)⟩,
    ⟨areaIndex (2,4,7),true,(28061/250000)⟩,
    ⟨areaIndex (0,4,9),true,(781/5000)⟩,
    ⟨areaIndex (1,5,9),false,(120279/200000)⟩,
    ⟨areaIndex (1,4,9),false,(497497/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(388827/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361481/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(320623/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 4,[533,
    33,
    12,
    504,
    492],⟨areaIndex (1,3,7),true,(105867/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    473,
    12,
    10,
    516],⟨areaIndex (2,8,9),true,(128449/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    484,
    31,
    490,
    6],⟨areaIndex (3,5,9),true,(54329/500000)⟩⟩,
    .regular ⟨.polynomial 7,[523,
    487,
    52,
    11,
    482],⟨areaIndex (1,3,8),true,(151483/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[20,
    481,
    524,
    492,
    493],⟨areaIndex (1,4,9),true,(195399/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    482,
    16,
    13,
    524],⟨areaIndex (3,8,9),true,(118969/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[528,
    484,
    19,
    488,
    10],⟨areaIndex (4,5,7),true,(98047/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[520,
    33,
    519,
    13,
    524],⟨areaIndex (6,8,9),true,(115959/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,8,9),true,(115959/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(98047/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118969/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195399/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151483/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54329/500000)⟩,
    ⟨areaIndex (2,8,9),true,(128449/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105867/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 13,[20,
    480,
    19,
    33,
    11],⟨areaIndex (7,8,9),true,(68723/500000)⟩⟩,
    .regular ⟨.polynomial 14,[56,
    493,
    513,
    17,
    511],⟨areaIndex (3,4,7),true,(1379/10000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    494,
    514,
    17,
    512],⟨areaIndex (3,5,7),true,(72489/500000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [28,
    534] ⟨areaIndex (1,2,3),true,(55713/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    106] ⟨areaIndex (1,7,8),true,(174483/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    502] ⟨areaIndex (2,3,4),true,(154469/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    500] ⟨areaIndex (3,5,6),true,(77707/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    501] ⟨areaIndex (2,3,5),true,(81197/500000)⟩]
def state60 : List Endpoint := [⟨areaIndex (2,3,5),true,(81197/500000)⟩,
    ⟨areaIndex (3,5,6),true,(77707/500000)⟩,
    ⟨areaIndex (2,3,4),true,(154469/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(174483/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55713/500000)⟩,
    ⟨areaIndex (3,5,7),true,(72489/500000)⟩,
    ⟨areaIndex (3,4,7),true,(1379/10000)⟩,
    ⟨areaIndex (7,8,9),true,(68723/500000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[570,
    512,
    47,
    569,
    38,
    51,
    13],⟨areaIndex (3,6,9),true,(138427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[571,
    513,
    48,
    570,
    36,
    511,
    22],⟨areaIndex (6,7,8),true,(82659/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[566,
    1,
    557,
    569,
    573,
    17,
    30],⟨areaIndex (1,6,7),true,(16943/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[564,
    58,
    560,
    51,
    42,
    27,
    503],⟨areaIndex (3,6,8),true,(31459/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[554,
    516,
    75,
    62,
    33,
    21,
    13],⟨areaIndex (4,6,7),true,(144783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[555,
    517,
    76,
    63,
    33,
    58,
    46],⟨areaIndex (6,7,9),true,(29203/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[550,
    7,
    77,
    549,
    17,
    510,
    504],⟨areaIndex (4,6,9),true,(21921/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[542,
    500,
    34,
    18,
    556,
    24,
    517],⟨areaIndex (2,7,9),true,(99511/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,7,9),true,(99511/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21921/200000)⟩,
    ⟨areaIndex (6,7,9),true,(29203/200000)⟩,
    ⟨areaIndex (4,6,7),true,(144783/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31459/200000)⟩,
    ⟨areaIndex (1,6,7),true,(16943/125000)⟩,
    ⟨areaIndex (6,7,8),true,(82659/500000)⟩,
    ⟨areaIndex (3,6,9),true,(138427/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[539,
    496,
    35,
    53,
    12,
    8,
    527],⟨areaIndex (2,3,9),true,(463/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[540,
    497,
    36,
    54,
    40,
    511],⟨areaIndex (3,5,9),false,(4902/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[541,
    498,
    37,
    55,
    25,
    15,
    510],⟨areaIndex (3,7,9),true,(109953/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[536,
    5,
    539,
    8,
    549,
    20,
    509],⟨areaIndex (4,5,6),true,(93619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[122,
    20,
    540,
    541,
    585,
    49,
    30],⟨areaIndex (0,4,6),true,(146167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[123,
    21,
    541,
    542,
    585,
    49,
    59],⟨areaIndex (0,5,6),true,(16193/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[519,
    507,
    24,
    518,
    54,
    577,
    50],⟨areaIndex (0,5,9),true,(202509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[520,
    508,
    25,
    519,
    46,
    553,
    547],⟨areaIndex (1,5,9),true,(128419/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (1,5,9),true,(128419/500000)⟩,
    ⟨areaIndex (0,5,9),true,(202509/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(16193/100000)⟩,
    ⟨areaIndex (0,4,6),true,(146167/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93619/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109953/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(4902/15625)⟩,
    ⟨areaIndex (2,3,9),true,(463/4000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[521,
    509,
    26,
    520,
    28,
    551],⟨areaIndex (1,8,9),false,(273221/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[522,
    510,
    27,
    521,
    17,
    533,
    42],⟨areaIndex (2,5,9),true,(6251/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[523,
    511,
    28,
    522,
    19,
    6,
    40],⟨areaIndex (5,6,9),true,(6101/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[524,
    512,
    29,
    523,
    24,
    28,
    40],⟨areaIndex (5,7,9),true,(19799/125000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    587,
    21],⟨areaIndex (0,3,5),true,(51293/125000)⟩⟩,
    .regular ⟨.polynomial 23,[588,
    577,
    17],⟨areaIndex (0,3,8),true,(68659/200000)⟩⟩,
    .regular ⟨.polynomial 24,[589,
    577,
    21],⟨areaIndex (0,3,9),true,(324427/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[576,
    41,
    516],⟨areaIndex (0,4,8),true,(1711/5000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,4,8),true,(1711/5000)⟩,
    ⟨areaIndex (0,3,9),true,(324427/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68659/200000)⟩,
    ⟨areaIndex (0,3,5),true,(51293/125000)⟩,
    ⟨areaIndex (5,7,9),true,(19799/125000)⟩,
    ⟨areaIndex (5,6,9),true,(6101/40000)⟩,
    ⟨areaIndex (2,5,9),true,(6251/40000)⟩,
    ⟨areaIndex (1,8,9),false,(273221/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 25,[577,
    9,
    512],⟨areaIndex (0,5,8),true,(388509/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[582,
    581,
    23],⟨areaIndex (0,7,8),true,(175659/500000)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    569,
    27],⟨areaIndex (1,3,5),true,(205021/500000)⟩⟩,
    .regular ⟨.polynomial 31,[570,
    555,
    26],⟨areaIndex (1,3,9),true,(324427/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[100,
    25,
    23],⟨areaIndex (1,4,7),true,(431499/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    557,
    23],⟨areaIndex (1,7,9),true,(374559/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[559,
    558,
    38],⟨areaIndex (1,8,9),true,(301959/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[45,
    13,
    519],⟨areaIndex (2,5,8),true,(94431/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,8),true,(94431/250000)⟩,
    ⟨areaIndex (1,8,9),true,(301959/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374559/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431499/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324427/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(205021/500000)⟩,
    ⟨areaIndex (0,7,8),true,(175659/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388509/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 37,[42,
    536,
    525],⟨areaIndex (3,4,8),true,(304969/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[43,
    46,
    521],⟨areaIndex (3,5,8),true,(320627/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[522,
    15,
    42],⟨areaIndex (5,6,8),true,(90371/250000)⟩⟩,
    .regular ⟨.polynomial 41,[523,
    15,
    42],⟨areaIndex (5,7,8),true,(194419/500000)⟩⟩,
    .regular ⟨.polynomial 0,[571,
    529,
    5],⟨areaIndex (1,4,9),false,(62187/125000)⟩⟩,
    .regular ⟨.polynomial 1,[568,
    525,
    6],⟨areaIndex (1,5,9),false,(300697/500000)⟩⟩,
    .regular ⟨.polynomial 42,[15,
    536,
    23,
    542,
    28],⟨areaIndex (0,4,9),true,(78101/500000)⟩⟩,
    .regular ⟨.polynomial 2,[588,
    45,
    10,
    559,
    581],⟨areaIndex (2,4,7),true,(22449/200000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,4,7),true,(22449/200000)⟩,
    ⟨areaIndex (0,4,9),true,(78101/500000)⟩,
    ⟨areaIndex (1,5,9),false,(300697/500000)⟩,
    ⟨areaIndex (1,4,9),false,(62187/125000)⟩,
    ⟨areaIndex (5,7,8),true,(194419/500000)⟩,
    ⟨areaIndex (5,6,8),true,(90371/250000)⟩,
    ⟨areaIndex (3,5,8),true,(320627/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304969/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 3,[44,
    576,
    74,
    52,
    586],⟨areaIndex (1,2,8),true,(37437/250000)⟩⟩,
    .regular ⟨.polynomial 4,[590,
    30,
    11,
    561,
    549],⟨areaIndex (1,3,7),true,(26467/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    530,
    11,
    10,
    573],⟨areaIndex (2,8,9),true,(32113/250000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    541,
    27,
    547,
    6],⟨areaIndex (3,5,9),true,(108659/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[580,
    544,
    47,
    11,
    539],⟨areaIndex (1,3,8),true,(30297/200000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    538,
    14,
    12,
    580],⟨areaIndex (3,8,9),true,(11897/100000)⟩⟩,
    .regular ⟨.polynomial 43,[578,
    574,
    30,
    575,
    29],⟨areaIndex (1,5,6),true,(161629/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[576,
    28,
    575,
    12,
    580],⟨areaIndex (6,8,9),true,(2899/25000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (6,8,9),true,(2899/25000)⟩,
    ⟨areaIndex (1,5,6),true,(161629/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(11897/100000)⟩,
    ⟨areaIndex (1,3,8),true,(30297/200000)⟩,
    ⟨areaIndex (3,5,9),true,(108659/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(32113/250000)⟩,
    ⟨areaIndex (1,3,7),true,(26467/250000)⟩,
    ⟨areaIndex (1,2,8),true,(37437/250000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 13,[18,
    536,
    17,
    28,
    10],⟨areaIndex (7,8,9),true,(2749/20000)⟩⟩,
    .regular ⟨.polynomial 14,[51,
    549,
    569,
    16,
    567],⟨areaIndex (3,4,7),true,(68951/500000)⟩⟩,
    .regular ⟨.polynomial 15,[50,
    550,
    570,
    16,
    568],⟨areaIndex (3,5,7),true,(144981/1000000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [21,
    34] ⟨areaIndex (1,7,8),true,(34897/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [17,
    554] ⟨areaIndex (3,5,6),true,(31083/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [21,
    555] ⟨areaIndex (2,3,5),true,(81199/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[624,
    566,
    40,
    623,
    31,
    45,
    10],⟨areaIndex (3,6,9),true,(138429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[625,
    567,
    41,
    624,
    29,
    565,
    19],⟨areaIndex (6,7,8),true,(4133/25000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (6,7,8),true,(4133/25000)⟩,
    ⟨areaIndex (3,6,9),true,(138429/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(81199/500000)⟩,
    ⟨areaIndex (3,5,6),true,(31083/200000)⟩,
    ⟨areaIndex (1,7,8),true,(34897/200000)⟩,
    ⟨areaIndex (3,5,7),true,(144981/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68951/500000)⟩,
    ⟨areaIndex (7,8,9),true,(2749/20000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[620,
    1,
    611,
    623,
    627,
    14,
    26],⟨areaIndex (1,6,7),true,(27109/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[618,
    52,
    614,
    44,
    35,
    24,
    557],⟨areaIndex (3,6,8),true,(9831/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[608,
    570,
    11,
    116,
    29,
    18,
    67],⟨areaIndex (4,6,7),true,(9049/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[609,
    571,
    12,
    117,
    29,
    51,
    39],⟨areaIndex (6,7,9),true,(146017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[591,
    548,
    29,
    44,
    64,
    6,
    579],⟨areaIndex (2,3,9),true,(115751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[592,
    549,
    30,
    45,
    34,
    563],⟨areaIndex (3,5,9),false,(313727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[593,
    550,
    31,
    46,
    20,
    11,
    562],⟨areaIndex (3,7,9),true,(54977/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[46,
    15,
    591,
    592,
    636,
    39,
    24],⟨areaIndex (0,4,6),true,(18271/125000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,4,6),true,(18271/125000)⟩,
    ⟨areaIndex (3,7,9),true,(54977/500000)⟩,
    ⟨areaIndex (3,5,9),false,(313727/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115751/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(146017/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(9049/62500)⟩,
    ⟨areaIndex (3,6,8),true,(9831/62500)⟩,
    ⟨areaIndex (1,6,7),true,(27109/200000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[569,
    557,
    18,
    568,
    43,
    627,
    39],⟨areaIndex (0,5,9),true,(20251/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[570,
    558,
    19,
    569,
    38,
    603,
    597],⟨areaIndex (1,5,9),true,(256839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[571,
    559,
    20,
    570,
    12,
    582,
    34],⟨areaIndex (2,5,9),true,(156277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[572,
    560,
    21,
    571,
    16,
    76,
    31],⟨areaIndex (5,7,9),true,(79197/500000)⟩⟩,
    .regular ⟨.polynomial 23,[635,
    624,
    10],⟨areaIndex (0,3,8),true,(5364/15625)⟩⟩,
    .regular ⟨.polynomial 24,[636,
    624,
    14],⟨areaIndex (0,3,9),true,(324429/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[623,
    5,
    558],⟨areaIndex (0,5,8),true,(38851/100000)⟩⟩,
    .regular ⟨.polynomial 26,[628,
    627,
    15],⟨areaIndex (0,7,8),true,(8783/25000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,7,8),true,(8783/25000)⟩,
    ⟨areaIndex (0,5,8),true,(38851/100000)⟩,
    ⟨areaIndex (0,3,9),true,(324429/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(5364/15625)⟩,
    ⟨areaIndex (5,7,9),true,(79197/500000)⟩,
    ⟨areaIndex (2,5,9),true,(156277/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(256839/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(20251/100000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 30,[25,
    615,
    19],⟨areaIndex (1,3,5),true,(102511/250000)⟩⟩,
    .regular ⟨.polynomial 31,[616,
    601,
    18],⟨areaIndex (1,3,9),true,(324429/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[146,
    17,
    15],⟨areaIndex (1,4,7),true,(431501/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[18,
    603,
    15],⟨areaIndex (1,7,9),true,(187281/500000)⟩⟩,
    .regular ⟨.polynomial 34,[605,
    604,
    28],⟨areaIndex (1,8,9),true,(7549/25000)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    10,
    565],⟨areaIndex (2,5,8),true,(377729/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[32,
    582,
    571],⟨areaIndex (3,4,8),true,(30497/100000)⟩⟩,
    .regular ⟨.polynomial 38,[33,
    35,
    567],⟨areaIndex (3,5,8),true,(320629/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,5,8),true,(320629/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(30497/100000)⟩,
    ⟨areaIndex (2,5,8),true,(377729/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(7549/25000)⟩,
    ⟨areaIndex (1,7,9),true,(187281/500000)⟩,
    ⟨areaIndex (1,4,7),true,(431501/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324429/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(102511/250000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 40,[568,
    61,
    32],⟨areaIndex (5,6,8),true,(72297/200000)⟩⟩,
    .regular ⟨.polynomial 41,[569,
    13,
    32],⟨areaIndex (5,7,8),true,(97211/250000)⟩⟩,
    .regular ⟨.polynomial 0,[617,
    575,
    5],⟨areaIndex (1,4,9),false,(99499/200000)⟩⟩,
    .regular ⟨.polynomial 1,[614,
    571,
    6],⟨areaIndex (1,5,9),false,(601393/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[14,
    582,
    19,
    588,
    22],⟨areaIndex (0,4,9),true,(156203/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[634,
    35,
    10,
    605,
    627],⟨areaIndex (2,4,7),true,(56123/500000)⟩⟩,
    .regular ⟨.polynomial 3,[90,
    622,
    120,
    41,
    632],⟨areaIndex (1,2,8),true,(149749/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[636,
    24,
    11,
    607,
    595],⟨areaIndex (1,3,7),true,(105869/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,3,7),true,(105869/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149749/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(56123/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156203/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601393/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(99499/200000)⟩,
    ⟨areaIndex (5,7,8),true,(97211/250000)⟩,
    ⟨areaIndex (5,6,8),true,(72297/200000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 5,[1,
    576,
    11,
    10,
    619],⟨areaIndex (2,8,9),true,(64227/500000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    587,
    23,
    593,
    6],⟨areaIndex (3,5,9),true,(5433/50000)⟩⟩,
    .regular ⟨.polynomial 7,[626,
    590,
    38,
    11,
    585],⟨areaIndex (1,3,8),true,(75743/500000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    584,
    14,
    12,
    626],⟨areaIndex (3,8,9),true,(118971/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[630,
    586,
    17,
    590,
    9],⟨areaIndex (4,5,7),true,(1532/15625)⟩⟩,
    .regular ⟨.polynomial 12,[622,
    74,
    621,
    12,
    626],⟨areaIndex (6,8,9),true,(115961/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[18,
    582,
    17,
    26,
    10],⟨areaIndex (7,8,9),true,(34363/250000)⟩⟩,
    .regular ⟨.polynomial 15,[41,
    595,
    615,
    15,
    613],⟨areaIndex (3,5,7),true,(144983/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,5,7),true,(144983/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(34363/250000)⟩,
    ⟨areaIndex (6,8,9),true,(115961/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(1532/15625)⟩,
    ⟨areaIndex (3,8,9),true,(118971/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(75743/500000)⟩,
    ⟨areaIndex (3,5,9),true,(5433/50000)⟩,
    ⟨areaIndex (2,8,9),true,(64227/500000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [38,
    614] ⟨areaIndex (2,6,8),true,(21931/200000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [21,
    80] ⟨areaIndex (1,7,8),true,(174487/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [17,
    600] ⟨areaIndex (3,5,6),true,(19427/125000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [21,
    601] ⟨areaIndex (2,3,5),true,(203/1250)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[670,
    612,
    86,
    669,
    30,
    39,
    10],⟨areaIndex (3,6,9),true,(13843/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[671,
    613,
    87,
    670,
    29,
    611,
    19],⟨areaIndex (6,7,8),true,(165321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[666,
    1,
    657,
    669,
    673,
    14,
    26],⟨areaIndex (1,6,7),true,(67773/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[664,
    44,
    660,
    39,
    34,
    24,
    603],⟨areaIndex (3,6,8),true,(157297/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,6,8),true,(157297/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67773/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165321/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(13843/100000)⟩,
    ⟨areaIndex (2,3,5),true,(203/1250)⟩,
    ⟨areaIndex (3,5,6),true,(19427/125000)⟩,
    ⟨areaIndex (1,7,8),true,(174487/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(21931/200000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[654,
    616,
    57,
    162,
    29,
    18,
    11],⟨areaIndex (4,6,7),true,(28957/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[655,
    617,
    58,
    163,
    29,
    97,
    37],⟨areaIndex (6,7,9),true,(73009/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[637,
    594,
    29,
    40,
    33,
    608],⟨areaIndex (3,5,9),false,(156863/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[638,
    595,
    30,
    41,
    19,
    11,
    607],⟨areaIndex (3,7,9),true,(21991/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[91,
    14,
    636,
    637,
    680,
    37,
    43],⟨areaIndex (0,5,6),true,(161931/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[614,
    602,
    17,
    613,
    9,
    625,
    31],⟨areaIndex (2,5,9),true,(156279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[615,
    603,
    18,
    614,
    11,
    98,
    29],⟨areaIndex (5,6,9),true,(76263/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[616,
    604,
    19,
    615,
    15,
    18,
    29],⟨areaIndex (5,7,9),true,(158397/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,7,9),true,(158397/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76263/500000)⟩,
    ⟨areaIndex (2,5,9),true,(156279/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161931/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(21991/200000)⟩,
    ⟨areaIndex (3,5,9),false,(156863/500000)⟩,
    ⟨areaIndex (6,7,9),true,(73009/500000)⟩,
    ⟨areaIndex (4,6,7),true,(28957/200000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 22,[3,
    679,
    13],⟨areaIndex (0,3,5),true,(410347/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[680,
    669,
    9],⟨areaIndex (0,3,8),true,(343297/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[681,
    669,
    13],⟨areaIndex (0,3,9),true,(32443/100000)⟩⟩,
    .regular ⟨.polynomial 45,[668,
    30,
    608],⟨areaIndex (0,4,8),true,(342203/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[673,
    672,
    14],⟨areaIndex (0,7,8),true,(351321/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[660,
    645,
    16],⟨areaIndex (1,3,9),true,(32443/100000)⟩⟩,
    .regular ⟨.polynomial 32,[190,
    15,
    13],⟨areaIndex (1,4,7),true,(431503/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[16,
    647,
    13],⟨areaIndex (1,7,9),true,(93641/250000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (1,7,9),true,(93641/250000)⟩,
    ⟨areaIndex (1,4,7),true,(431503/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(32443/100000)⟩,
    ⟨areaIndex (0,7,8),true,(351321/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(342203/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(32443/100000)⟩,
    ⟨areaIndex (0,3,8),true,(343297/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(410347/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 34,[649,
    648,
    26],⟨areaIndex (1,8,9),true,(301961/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[32,
    634,
    614],⟨areaIndex (2,4,8),true,(157227/500000)⟩⟩,
    .regular ⟨.polynomial 36,[33,
    12,
    610],⟨areaIndex (2,5,8),true,(377733/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[31,
    627,
    616],⟨areaIndex (3,4,8),true,(304971/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[32,
    34,
    612],⟨areaIndex (3,5,8),true,(320631/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[618,
    118,
    31],⟨areaIndex (4,6,8),true,(159283/500000)⟩⟩,
    .regular ⟨.polynomial 40,[614,
    15,
    32],⟨areaIndex (5,6,8),true,(361487/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[615,
    15,
    32],⟨areaIndex (5,7,8),true,(388849/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (5,7,8),true,(388849/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361487/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(159283/500000)⟩,
    ⟨areaIndex (3,5,8),true,(320631/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304971/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377733/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(157227/500000)⟩,
    ⟨areaIndex (1,8,9),true,(301961/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 0,[663,
    621,
    7],⟨areaIndex (1,4,9),false,(248747/500000)⟩⟩,
    .regular ⟨.polynomial 1,[660,
    617,
    8],⟨areaIndex (1,5,9),false,(37587/62500)⟩⟩,
    .regular ⟨.polynomial 42,[15,
    628,
    65,
    634,
    23],⟨areaIndex (0,4,9),true,(39051/250000)⟩⟩,
    .regular ⟨.polynomial 3,[135,
    667,
    165,
    40,
    677],⟨areaIndex (1,2,8),true,(599/4000)⟩⟩,
    .regular ⟨.polynomial 4,[681,
    24,
    12,
    652,
    640],⟨areaIndex (1,3,7),true,(10587/100000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    621,
    12,
    10,
    664],⟨areaIndex (2,8,9),true,(25691/200000)⟩⟩,
    .regular ⟨.polynomial 7,[670,
    634,
    36,
    10,
    629],⟨areaIndex (1,3,8),true,(151487/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    628,
    14,
    11,
    670],⟨areaIndex (3,8,9),true,(29743/250000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,8,9),true,(29743/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151487/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(25691/200000)⟩,
    ⟨areaIndex (1,3,7),true,(10587/100000)⟩,
    ⟨areaIndex (1,2,8),true,(599/4000)⟩,
    ⟨areaIndex (0,4,9),true,(39051/250000)⟩,
    ⟨areaIndex (1,5,9),false,(37587/62500)⟩,
    ⟨areaIndex (1,4,9),false,(248747/500000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 15,[36,
    636,
    656,
    11,
    654],⟨areaIndex (3,5,7),true,(18123/125000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [17,
    120] ⟨areaIndex (1,7,8),true,(21811/125000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [12,
    643] ⟨areaIndex (3,4,6),true,(78247/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [17,
    644] ⟨areaIndex (2,3,4),true,(77237/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [13,
    642] ⟨areaIndex (3,5,6),true,(155417/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    643] ⟨areaIndex (2,3,5),true,(162401/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[712,
    654,
    33,
    711,
    25,
    652,
    14],⟨areaIndex (6,7,8),true,(82661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[693,
    655,
    96,
    201,
    23,
    135,
    31],⟨areaIndex (6,7,9),true,(146019/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (6,7,9),true,(146019/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82661/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162401/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155417/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(77237/500000)⟩,
    ⟨areaIndex (3,4,6),true,(78247/500000)⟩,
    ⟨areaIndex (1,7,8),true,(21811/125000)⟩,
    ⟨areaIndex (3,5,7),true,(18123/125000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[675,
    17,
    673,
    97,
    148,
    2,
    663],⟨areaIndex (2,3,6),true,(106163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[676,
    633,
    24,
    79,
    149,
    3,
    664],⟨areaIndex (2,3,9),true,(115753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[129,
    52,
    674,
    675,
    719,
    30,
    15],⟨areaIndex (0,4,6),true,(146169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[652,
    640,
    11,
    651,
    34,
    710,
    76],⟨areaIndex (0,5,9),true,(202511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[653,
    641,
    12,
    652,
    6,
    664,
    25],⟨areaIndex (2,5,9),true,(3907/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[654,
    642,
    13,
    653,
    4,
    664,
    52],⟨areaIndex (2,6,9),true,(12291/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[655,
    643,
    14,
    654,
    13,
    57,
    22],⟨areaIndex (5,7,9),true,(79199/500000)⟩⟩,
    .regular ⟨.polynomial 22,[42,
    718,
    10],⟨areaIndex (0,3,5),true,(102587/250000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,3,5),true,(102587/250000)⟩,
    ⟨areaIndex (5,7,9),true,(79199/500000)⟩,
    ⟨areaIndex (2,6,9),true,(12291/125000)⟩,
    ⟨areaIndex (2,5,9),true,(3907/25000)⟩,
    ⟨areaIndex (0,5,9),true,(202511/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146169/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115753/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106163/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 45,[705,
    21,
    645],⟨areaIndex (0,4,8),true,(85551/250000)⟩⟩,
    .regular ⟨.polynomial 25,[706,
    5,
    641],⟨areaIndex (0,5,8),true,(388511/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[711,
    710,
    11],⟨areaIndex (0,7,8),true,(175661/500000)⟩⟩,
    .regular ⟨.polynomial 28,[213,
    683,
    5],⟨areaIndex (1,2,9),true,(319757/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[109,
    699,
    15],⟨areaIndex (1,3,5),true,(205023/500000)⟩⟩,
    .regular ⟨.polynomial 33,[54,
    685,
    13],⟨areaIndex (1,7,9),true,(74913/200000)⟩⟩,
    .regular ⟨.polynomial 36,[24,
    9,
    646],⟨areaIndex (2,5,8),true,(75547/200000)⟩⟩,
    .regular ⟨.polynomial 37,[23,
    663,
    652],⟨areaIndex (3,4,8),true,(76243/250000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,4,8),true,(76243/250000)⟩,
    ⟨areaIndex (2,5,8),true,(75547/200000)⟩,
    ⟨areaIndex (1,7,9),true,(74913/200000)⟩,
    ⟨areaIndex (1,3,5),true,(205023/500000)⟩,
    ⟨areaIndex (1,2,9),true,(319757/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(175661/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388511/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(85551/250000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 38,[24,
    70,
    648],⟨areaIndex (3,5,8),true,(40079/125000)⟩⟩,
    .regular ⟨.polynomial 5,[29,
    649,
    40,
    2,
    692],⟨areaIndex (2,8,9),true,(16057/125000)⟩⟩,
    .regular ⟨.polynomial 7,[698,
    662,
    24,
    2,
    657],⟨areaIndex (1,3,8),true,(2367/15625)⟩⟩,
    .regular ⟨.polynomial 13,[5,
    651,
    42,
    12,
    33],⟨areaIndex (7,8,9),true,(27491/200000)⟩⟩,
    .regular ⟨.polynomial 14,[24,
    664,
    684,
    4,
    682],⟨areaIndex (3,4,7),true,(27581/200000)⟩⟩,
    .regular ⟨.polynomial 15,[23,
    665,
    685,
    4,
    683],⟨areaIndex (3,5,7),true,(28997/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[727,
    61,
    723,
    19,
    52,
    6,
    666],⟨areaIndex (3,6,8),true,(78649/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[698,
    655,
    46,
    101,
    34,
    1,
    667],⟨areaIndex (3,7,9),true,(27489/250000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (3,7,9),true,(27489/250000)⟩,
    ⟨areaIndex (3,6,8),true,(78649/500000)⟩,
    ⟨areaIndex (3,5,7),true,(28997/200000)⟩,
    ⟨areaIndex (3,4,7),true,(27581/200000)⟩,
    ⟨areaIndex (7,8,9),true,(27491/200000)⟩,
    ⟨areaIndex (1,3,8),true,(2367/15625)⟩,
    ⟨areaIndex (2,8,9),true,(16057/125000)⟩,
    ⟨areaIndex (3,5,8),true,(40079/125000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[673,
    661,
    32,
    672,
    5,
    703],⟨areaIndex (1,8,9),false,(546441/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[736,
    725,
    2],⟨areaIndex (0,3,8),true,(171649/500000)⟩⟩,
    .regular ⟨.polynomial 35,[8,
    683,
    663],⟨areaIndex (2,4,8),true,(39307/125000)⟩⟩,
    .regular ⟨.polynomial 36,[9,
    22,
    659],⟨areaIndex (2,5,8),true,(47217/125000)⟩⟩,
    .regular ⟨.polynomial 41,[660,
    21,
    8],⟨areaIndex (5,7,8),true,(388853/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[722,
    8,
    54,
    693,
    715],⟨areaIndex (2,4,7),true,(112247/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[710,
    702,
    185,
    703,
    5],⟨areaIndex (1,4,6),true,(151173/1000000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [17,
    6] ⟨areaIndex (1,7,8),true,(174489/1000000)⟩]
def state82 : List Endpoint := [⟨areaIndex (1,7,8),true,(174489/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(151173/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112247/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(388853/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(47217/125000)⟩,
    ⟨areaIndex (2,4,8),true,(39307/125000)⟩,
    ⟨areaIndex (0,3,8),true,(171649/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546441/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [5,
    681] ⟨areaIndex (2,3,4),true,(6179/40000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    679] ⟨areaIndex (2,3,5),true,(162403/1000000)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[728,
    690,
    131,
    236,
    59,
    4,
    85],⟨areaIndex (4,6,7),true,(72393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[714,
    672,
    58,
    190,
    728,
    5,
    689],⟨areaIndex (2,7,9),true,(12439/125000)⟩⟩,
    .regular ⟨.polynomial 27,[5,
    238,
    695],⟨areaIndex (1,2,4),true,(186301/500000)⟩⟩,
    .regular ⟨.polynomial 29,[6,
    724,
    42],⟨areaIndex (1,3,4),true,(400667/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[7,
    79,
    3],⟨areaIndex (1,4,7),true,(86301/200000)⟩⟩,
    .regular ⟨.polynomial 10,[721,
    677,
    0,
    681,
    54],⟨areaIndex (4,5,7),true,(98049/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (4,5,7),true,(98049/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(86301/200000)⟩,
    ⟨areaIndex (1,3,4),true,(400667/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(186301/500000)⟩,
    ⟨areaIndex (2,7,9),true,(12439/125000)⟩,
    ⟨areaIndex (4,6,7),true,(72393/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162403/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(6179/40000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[734,
    696,
    137,
    242,
    1,
    10,
    0],⟨areaIndex (4,6,7),true,(144787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[735,
    697,
    138,
    243,
    27,
    5,
    34],⟨areaIndex (6,7,9),true,(7301/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[691,
    679,
    50,
    690,
    20,
    2,
    13],⟨areaIndex (5,7,9),true,(158399/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[12,
    84,
    2],⟨areaIndex (1,4,7),true,(215753/500000)⟩⟩,
    .regular ⟨.polynomial 33,[85,
    716,
    2],⟨areaIndex (1,7,9),true,(187283/500000)⟩⟩,
    .regular ⟨.polynomial 13,[0,
    677,
    68,
    2,
    59],⟨areaIndex (7,8,9),true,(8591/62500)⟩⟩,
    .regular ⟨.polynomial 41,[678,
    3,
    0],⟨areaIndex (5,7,8),true,(77771/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[761,
    703,
    82,
    760,
    36,
    701,
    0],⟨areaIndex (6,7,8),true,(165323/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (6,7,8),true,(165323/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(77771/200000)⟩,
    ⟨areaIndex (7,8,9),true,(8591/62500)⟩,
    ⟨areaIndex (1,7,9),true,(187283/500000)⟩,
    ⟨areaIndex (1,4,7),true,(215753/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158399/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(7301/50000)⟩,
    ⟨areaIndex (4,6,7),true,(144787/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 26,[749,
    748,
    0],⟨areaIndex (0,7,8),true,(351323/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,7,8),true,(351323/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def bounds : List Endpoint := state85

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage47Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed86 S ht hg hbox hs,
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
  have h73 := replayFast_sound hs S.domain.area_vars hc h72 checked72
  have h74 := replayFast_sound hs S.domain.area_vars hc h73 checked73
  have h75 := replayFast_sound hs S.domain.area_vars hc h74 checked74
  have h76 := replayFast_sound hs S.domain.area_vars hc h75 checked75
  have h77 := replayFast_sound hs S.domain.area_vars hc h76 checked76
  have h78 := replayFast_sound hs S.domain.area_vars hc h77 checked77
  have h79 := replayFast_sound hs S.domain.area_vars hc h78 checked78
  have h80 := replayFast_sound hs S.domain.area_vars hc h79 checked79
  have h81 := replayFast_sound hs S.domain.area_vars hc h80 checked80
  have h82 := replayFast_sound hs S.domain.area_vars hc h81 checked81
  have h83 := replayFast_sound hs S.domain.area_vars hc h82 checked82
  have h84 := replayFast_sound hs S.domain.area_vars hc h83 checked83
  have h85 := replayFast_sound hs S.domain.area_vars hc h84 checked84
  have h86 := replayFast_sound hs S.domain.area_vars hc h85 checked85
  exact h86

theorem bound962 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(55713/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound991 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,5,6),true,(93619/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1047 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(161629/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1083 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(256839/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(161931/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(76263/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1167 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(32443/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1174 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(32443/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1178 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(301961/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1183 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(159283/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1185 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(361487/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1212 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(115753/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1216 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(146169/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1224 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(102587/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(85551/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1227 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(388511/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1230 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(319757/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1232 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(205023/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1236 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(76243/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1237 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(40079/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1244 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(2367/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1246 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(27581/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1249 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(78649/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1250 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(27489/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1252 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(546441/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1253 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(171649/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1254 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(39307/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(47217/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1262 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(174489/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1263 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(6179/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1264 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(162403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1266 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(12439/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1274 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(186301/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1275 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(400667/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1279 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,7),true,(144787/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1281 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(158399/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1284 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(215753/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1285 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(187283/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(77771/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1291 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(351323/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Areas
