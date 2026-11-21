module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 49 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Areas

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

theorem previous48 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(356208216291/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (356208216291/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(205201/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound952 S ht (previous48 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(85831/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1029 S ht (previous48 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(10007018693/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (10007018693/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(20279/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1050 S ht (previous48 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(32178012629/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (32178012629/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(146189/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1054 S ht (previous48 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870191/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870191/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(68451/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1053 S ht (previous48 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(161939/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound861 S ht (previous48 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(194263/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound882 S ht (previous48 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(175681/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1009 S ht (previous48 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(27859/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound750 S ht (previous48 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(74523/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound885 S ht (previous48 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(142483303217/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (142483303217/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(39971/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound957 S ht (previous48 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(400721/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1011 S ht (previous48 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(446217/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (446217/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(205051/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound959 S ht (previous48 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(119778790331/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (119778790331/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(23578552497/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (23578552497/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(151517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1023 S ht (previous48 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(20279/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1051 S ht (previous48 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(666484600981/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (666484600981/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(75591/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound831 S ht (previous48 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(86317/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1012 S ht (previous48 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(446217/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (446217/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(161639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound832 S ht (previous48 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(412027969907/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (412027969907/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(996250568597/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (996250568597/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(128427/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound944 S ht (previous48 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(87263/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1038 S ht (previous48 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(187313/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1031 S ht (previous48 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(758031894553/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (758031894553/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(302033/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound964 S ht (previous48 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(154513/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1039 S ht (previous48 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(81223/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1040 S ht (previous48 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(309751071819/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (309751071819/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(57887/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1041 S ht (previous48 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(78631/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1032 S ht (previous48 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(377831/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1045 S ht (previous48 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(49767/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound931 S ht (previous48 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(425491565107/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (425491565107/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(137959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1047 S ht (previous48 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(305017/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1016 S ht (previous48 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(260217244371/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (260217244371/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(64141/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1017 S ht (previous48 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(583163/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (583163/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(3437/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound939 S ht (previous48 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93623/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound777 S ht (previous48 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(39831/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound969 S ht (previous48 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(388294017447/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (388294017447/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(36159/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound971 S ht (previous48 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(152557/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound869 S ht (previous48 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(389009/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1046 S ht (previous48 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(158461/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage48Areas.bound1043 S ht (previous48 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage49Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(158461/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389009/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152557/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(36159/100000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(388294017447/500000000000)⟩,
    ⟨areaIndex (4,6,8),true,(39831/125000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93623/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(3437/31250)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(583163/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(64141/200000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(260217244371/500000000000)⟩,
    ⟨areaIndex (3,4,8),true,(305017/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(137959/1000000)⟩,
    ⟨areaIndex (2,7,9),false,(425491565107/1000000000000)⟩,
    ⟨areaIndex (2,7,9),true,(49767/500000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(377831/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(78631/250000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(57887/500000)⟩,
    ⟨areaIndex (2,3,8),false,(309751071819/1000000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(81223/500000)⟩,
    ⟨areaIndex (2,3,4),true,(154513/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302033/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(758031894553/1000000000000)⟩,
    ⟨areaIndex (1,7,9),true,(187313/500000)⟩,
    ⟨areaIndex (1,7,8),true,(87263/500000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(128427/500000)⟩,
    ⟨areaIndex (1,5,8),false,(996250568597/1000000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(412027969907/1000000000000)⟩,
    ⟨areaIndex (1,5,6),true,(161639/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(446217/500000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(86317/200000)⟩,
    ⟨areaIndex (1,4,6),true,(75591/500000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(666484600981/1000000000000)⟩,
    ⟨areaIndex (1,3,9),true,(20279/62500)⟩,
    ⟨areaIndex (1,3,8),true,(151517/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(23578552497/50000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(119778790331/125000000000)⟩,
    ⟨areaIndex (1,3,5),true,(205051/500000)⟩,
    ⟨areaIndex (1,3,4),false,(446217/500000)⟩,
    ⟨areaIndex (1,3,4),true,(400721/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(39971/125000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(142483303217/200000000000)⟩,
    ⟨areaIndex (1,2,4),true,(74523/200000)⟩,
    ⟨areaIndex (1,2,3),true,(27859/250000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(175681/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(194263/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161939/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68451/200000)⟩,
    ⟨areaIndex (0,4,7),false,(870191/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146189/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(32178012629/50000000000)⟩,
    ⟨areaIndex (0,3,9),true,(20279/62500)⟩,
    ⟨areaIndex (0,3,8),false,(10007018693/15625000000)⟩,
    ⟨areaIndex (0,3,8),true,(85831/250000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(205201/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(356208216291/500000000000)⟩,
    ⟨areaIndex (0,1,8),true,(279/1000)⟩,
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

def relation11 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def terms15 : SignedPoly := [((1),[(0,1,8),
    (0,3,8)]),
    ((-1023/1000),[(0,1,8)]),
    ((1023/1000),[(0,1,3)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .affine (0,3,6,9)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,5,8,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,6,7,8)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,2,4,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,3,4,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,3,5,6)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,3,6,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,4,6,7)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,6,7,9)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,6,8,9)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (2,4,8,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (2,5,8,9)
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .affine (3,4,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (3,5,8,9)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .affine (4,6,8,9)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (5,6,8,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (5,7,8,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def terms41 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause41 : Clause := [(terms41.index facts).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .affine (0,3,5,6)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .affine (0,3,6,8)
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .affine (0,4,8,9)
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def terms45 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause45 : Clause := [(terms45.index facts).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .affine (1,2,6,9)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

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
    clause46]

def steps0 : List Step := [.regular ⟨.polynomial 0,[45,
    5,
    34],⟨areaIndex (1,4,9),false,(497401/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[42,
    1,
    35],⟨areaIndex (1,5,9),false,(300609/500000)⟩⟩,
    .regular ⟨.polynomial 2,[62,
    20,
    49,
    33,
    55],⟨areaIndex (2,4,7),true,(112321/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[66,
    49,
    65,
    55,
    60],⟨areaIndex (1,2,8),true,(9361/62500)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    15,
    40,
    35,
    23],⟨areaIndex (1,3,7),true,(105921/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    39,
    27,
    46],⟨areaIndex (2,8,9),true,(8033/62500)⟩⟩,
    .regular ⟨.polynomial 6,[57,
    15,
    46,
    21,
    5],⟨areaIndex (3,5,9),true,(10869/100000)⟩⟩,
    .regular ⟨.polynomial 7,[53,
    19,
    44,
    24,
    14],⟨areaIndex (1,3,8),true,(151519/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(151519/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(10869/100000)⟩,
    ⟨areaIndex (2,8,9),true,(8033/62500)⟩,
    ⟨areaIndex (1,3,7),true,(105921/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(9361/62500)⟩,
    ⟨areaIndex (2,4,7),true,(112321/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300609/500000)⟩,
    ⟨areaIndex (1,4,9),false,(497401/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[66,
    13,
    54,
    23,
    24],⟨areaIndex (1,4,9),true,(195417/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    14,
    43,
    26,
    54],⟨areaIndex (3,8,9),true,(59509/500000)⟩⟩,
    .regular ⟨.polynomial 10,[59,
    16,
    57,
    19,
    9],⟨areaIndex (4,5,7),true,(49041/500000)⟩⟩,
    .regular ⟨.polynomial 11,[50,
    14,
    49,
    15,
    54],⟨areaIndex (6,8,9),true,(116049/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[48,
    12,
    46,
    13,
    10],⟨areaIndex (7,8,9),true,(27511/200000)⟩⟩,
    .regular ⟨.polynomial 13,[46,
    25,
    44,
    30,
    42],⟨areaIndex (3,4,7),true,(137969/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[46,
    26,
    45,
    28,
    43],⟨areaIndex (3,5,7),true,(145061/1000000)⟩⟩,
    .support 15 ⟨areaIndex (0,1,8),areaIndex (0,3,8),areaIndex (0,1,3),(1023/1000)⟩ [98,
    92] ⟨areaIndex (0,1,3),true,(26083/250000)⟩]
def state1 : List Endpoint := [⟨areaIndex (0,1,3),true,(26083/250000)⟩,
    ⟨areaIndex (3,5,7),true,(145061/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(137969/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(27511/200000)⟩,
    ⟨areaIndex (6,8,9),true,(116049/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(49041/500000)⟩,
    ⟨areaIndex (3,8,9),true,(59509/500000)⟩,
    ⟨areaIndex (1,4,9),true,(195417/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [75,
    66] ⟨areaIndex (1,2,3),true,(111439/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [25,
    33] ⟨areaIndex (3,4,6),true,(156541/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [43,
    34] ⟨areaIndex (2,3,4),true,(30903/200000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    32] ⟨areaIndex (3,5,6),true,(19433/125000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [42,
    33] ⟨areaIndex (2,3,5),true,(162447/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[103,
    44,
    91,
    102,
    97,
    49,
    14],⟨areaIndex (3,6,9),true,(138467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[104,
    45,
    92,
    103,
    87,
    43,
    24],⟨areaIndex (6,7,8),true,(20671/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[98,
    1,
    89,
    102,
    110,
    6,
    82],⟨areaIndex (1,2,6),true,(64217/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,2,6),true,(64217/500000)⟩,
    ⟨areaIndex (6,7,8),true,(20671/125000)⟩,
    ⟨areaIndex (3,6,9),true,(138467/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162447/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(19433/125000)⟩,
    ⟨areaIndex (2,3,4),true,(30903/200000)⟩,
    ⟨areaIndex (3,4,6),true,(156541/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111439/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[99,
    2,
    90,
    103,
    108,
    19,
    60],⟨areaIndex (1,6,7),true,(33891/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[86,
    48,
    69,
    1,
    72,
    22,
    14],⟨areaIndex (4,6,7),true,(9053/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[87,
    49,
    70,
    2,
    62,
    46,
    27],⟨areaIndex (6,7,9),true,(36517/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[82,
    7,
    71,
    81,
    18,
    42,
    36],⟨areaIndex (4,6,9),true,(6851/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[73,
    33,
    62,
    19,
    88,
    25,
    49],⟨areaIndex (2,7,9),true,(49769/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[70,
    29,
    63,
    69,
    12,
    8,
    59],⟨areaIndex (2,3,9),true,(4631/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[71,
    30,
    64,
    70,
    86,
    43],⟨areaIndex (3,5,9),false,(62729/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[72,
    31,
    65,
    71,
    26,
    16,
    43],⟨areaIndex (3,7,9),true,(109989/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,7,9),true,(109989/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(62729/200000)⟩,
    ⟨areaIndex (2,3,9),true,(4631/40000)⟩,
    ⟨areaIndex (2,7,9),true,(49769/500000)⟩,
    ⟨areaIndex (4,6,9),true,(6851/62500)⟩,
    ⟨areaIndex (6,7,9),true,(36517/250000)⟩,
    ⟨areaIndex (4,6,7),true,(9053/62500)⟩,
    ⟨areaIndex (1,6,7),true,(33891/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[48,
    37,
    22,
    47,
    112,
    106,
    101],⟨areaIndex (0,5,9),true,(6329/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[49,
    38,
    23,
    48,
    89,
    82,
    75],⟨areaIndex (1,5,9),true,(32107/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[50,
    39,
    24,
    49,
    26,
    79],⟨areaIndex (1,8,9),false,(68301/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[51,
    40,
    25,
    50,
    14,
    62,
    57],⟨areaIndex (2,5,9),true,(39077/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[52,
    41,
    26,
    51,
    16,
    46,
    40],⟨areaIndex (5,6,9),true,(76279/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[53,
    42,
    27,
    52,
    22,
    26,
    39],⟨areaIndex (5,7,9),true,(2476/15625)⟩⟩,
    .regular ⟨.polynomial 21,[117,
    104,
    16],⟨areaIndex (0,3,9),true,(324467/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[103,
    6,
    39],⟨areaIndex (0,5,8),true,(24283/62500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,8),true,(24283/62500)⟩,
    ⟨areaIndex (0,3,9),true,(324467/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(2476/15625)⟩,
    ⟨areaIndex (5,6,9),true,(76279/500000)⟩,
    ⟨areaIndex (2,5,9),true,(39077/250000)⟩,
    ⟨areaIndex (1,8,9),false,(68301/125000)⟩,
    ⟨areaIndex (1,5,9),true,(32107/125000)⟩,
    ⟨areaIndex (0,5,9),true,(6329/31250)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 23,[108,
    107,
    17],⟨areaIndex (0,7,8),true,(43921/125000)⟩⟩,
    .regular ⟨.polynomial 24,[89,
    17,
    67],⟨areaIndex (1,2,4),true,(46577/125000)⟩⟩,
    .regular ⟨.polynomial 25,[90,
    96,
    24],⟨areaIndex (1,3,4),true,(400723/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[87,
    97,
    23],⟨areaIndex (1,3,5),true,(410103/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[98,
    82,
    22],⟨areaIndex (1,3,9),true,(324467/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[93,
    20,
    19],⟨areaIndex (1,4,7),true,(215797/500000)⟩⟩,
    .regular ⟨.polynomial 29,[21,
    84,
    19],⟨areaIndex (1,7,9),true,(46829/125000)⟩⟩,
    .regular ⟨.polynomial 30,[86,
    85,
    35],⟨areaIndex (1,8,9),true,(302049/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,8,9),true,(302049/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(46829/125000)⟩,
    ⟨areaIndex (1,4,7),true,(215797/500000)⟩,
    ⟨areaIndex (1,3,9),true,(324467/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(410103/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(400723/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(46577/125000)⟩,
    ⟨areaIndex (0,7,8),true,(43921/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 31,[42,
    72,
    53],⟨areaIndex (2,4,8),true,(9829/31250)⟩⟩,
    .regular ⟨.polynomial 32,[43,
    13,
    49],⟨areaIndex (2,5,8),true,(94459/250000)⟩⟩,
    .regular ⟨.polynomial 33,[40,
    65,
    55],⟨areaIndex (3,4,8),true,(152509/500000)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    44,
    51],⟨areaIndex (3,5,8),true,(80177/250000)⟩⟩,
    .regular ⟨.polynomial 35,[57,
    24,
    40],⟨areaIndex (4,6,8),true,(63733/200000)⟩⟩,
    .regular ⟨.polynomial 36,[53,
    16,
    41],⟨areaIndex (5,6,8),true,(361607/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[54,
    16,
    41],⟨areaIndex (5,7,8),true,(389019/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[100,
    60,
    7],⟨areaIndex (1,4,9),false,(99477/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,4,9),false,(99477/200000)⟩,
    ⟨areaIndex (5,7,8),true,(389019/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361607/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(63733/200000)⟩,
    ⟨areaIndex (3,5,8),true,(80177/250000)⟩,
    ⟨areaIndex (3,4,8),true,(152509/500000)⟩,
    ⟨areaIndex (2,5,8),true,(94459/250000)⟩,
    ⟨areaIndex (2,4,8),true,(9829/31250)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 1,[97,
    56,
    8],⟨areaIndex (1,5,9),false,(300601/500000)⟩⟩,
    .regular ⟨.polynomial 38,[18,
    66,
    24,
    72,
    26],⟨areaIndex (0,4,9),true,(156261/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[118,
    44,
    12,
    89,
    111],⟨areaIndex (2,4,7),true,(4493/40000)⟩⟩,
    .regular ⟨.polynomial 3,[42,
    105,
    17,
    51,
    116],⟨areaIndex (1,2,8),true,(7489/50000)⟩⟩,
    .regular ⟨.polynomial 4,[120,
    28,
    13,
    91,
    79],⟨areaIndex (1,3,7),true,(105923/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    61,
    13,
    11,
    102],⟨areaIndex (2,8,9),true,(16067/125000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    71,
    28,
    77,
    6],⟨areaIndex (3,5,9),true,(54347/500000)⟩⟩,
    .regular ⟨.polynomial 7,[109,
    75,
    100,
    12,
    70],⟨areaIndex (1,3,8),true,(947/6250)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,3,8),true,(947/6250)⟩,
    ⟨areaIndex (3,5,9),true,(54347/500000)⟩,
    ⟨areaIndex (2,8,9),true,(16067/125000)⟩,
    ⟨areaIndex (1,3,7),true,(105923/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(7489/50000)⟩,
    ⟨areaIndex (2,4,7),true,(4493/40000)⟩,
    ⟨areaIndex (0,4,9),true,(156261/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300601/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 8,[21,
    69,
    110,
    79,
    80],⟨areaIndex (1,4,9),true,(97709/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    70,
    17,
    14,
    110],⟨areaIndex (3,8,9),true,(7439/62500)⟩⟩,
    .regular ⟨.polynomial 10,[115,
    72,
    20,
    75,
    10],⟨areaIndex (4,5,7),true,(98087/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[113,
    105,
    2,
    106,
    32],⟨areaIndex (1,4,6),true,(30237/200000)⟩⟩,
    .regular ⟨.polynomial 40,[110,
    106,
    34,
    107,
    33],⟨areaIndex (1,5,6),true,(80821/500000)⟩⟩,
    .regular ⟨.polynomial 11,[108,
    32,
    107,
    15,
    112],⟨areaIndex (6,8,9),true,(116053/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    70,
    22,
    32,
    13],⟨areaIndex (7,8,9),true,(27513/200000)⟩⟩,
    .regular ⟨.polynomial 13,[52,
    83,
    102,
    20,
    100],⟨areaIndex (3,4,7),true,(13797/100000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7),true,(13797/100000)⟩,
    ⟨areaIndex (7,8,9),true,(27513/200000)⟩,
    ⟨areaIndex (6,8,9),true,(116053/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(80821/500000)⟩,
    ⟨areaIndex (1,4,6),true,(30237/200000)⟩,
    ⟨areaIndex (4,5,7),true,(98087/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(7439/62500)⟩,
    ⟨areaIndex (1,4,9),true,(97709/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 14,[51,
    84,
    103,
    20,
    101],⟨areaIndex (3,5,7),true,(72531/500000)⟩⟩,
    .support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [26,
    38] ⟨areaIndex (1,7,8),true,(43633/250000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [21,
    90] ⟨areaIndex (3,4,6),true,(156549/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    91] ⟨areaIndex (2,3,4),true,(154517/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [22,
    89] ⟨areaIndex (3,5,6),true,(9717/62500)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [27,
    90] ⟨areaIndex (2,3,5),true,(162449/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[160,
    101,
    148,
    159,
    39,
    48,
    15],⟨areaIndex (3,6,9),true,(13847/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[161,
    102,
    149,
    160,
    38,
    100,
    24],⟨areaIndex (6,7,8),true,(16537/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (6,7,8),true,(16537/100000)⟩,
    ⟨areaIndex (3,6,9),true,(13847/100000)⟩,
    ⟨areaIndex (2,3,5),true,(162449/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(9717/62500)⟩,
    ⟨areaIndex (2,3,4),true,(154517/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156549/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(43633/250000)⟩,
    ⟨areaIndex (3,5,7),true,(72531/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[155,
    1,
    146,
    159,
    164,
    19,
    33],⟨areaIndex (1,6,7),true,(27113/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[153,
    55,
    149,
    154,
    159,
    30,
    93],⟨areaIndex (3,6,8),true,(78663/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[143,
    105,
    13,
    58,
    36,
    23,
    15],⟨areaIndex (4,6,7),true,(72427/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[144,
    106,
    14,
    59,
    36,
    54,
    45],⟨areaIndex (6,7,9),true,(18259/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[129,
    89,
    36,
    19,
    144,
    25,
    105],⟨areaIndex (2,7,9),true,(4977/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[126,
    85,
    37,
    51,
    68,
    7,
    115],⟨areaIndex (2,3,9),true,(115777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[127,
    86,
    38,
    52,
    42,
    99],⟨areaIndex (3,5,9),false,(62727/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[128,
    87,
    39,
    53,
    26,
    14,
    99],⟨areaIndex (3,7,9),true,(10999/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9),true,(10999/100000)⟩,
    ⟨areaIndex (3,5,9),false,(62727/200000)⟩,
    ⟨areaIndex (2,3,9),true,(115777/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(4977/50000)⟩,
    ⟨areaIndex (6,7,9),true,(18259/125000)⟩,
    ⟨areaIndex (4,6,7),true,(72427/500000)⟩,
    ⟨areaIndex (3,6,8),true,(78663/500000)⟩,
    ⟨areaIndex (1,6,7),true,(27113/200000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[123,
    4,
    126,
    7,
    137,
    21,
    97],⟨areaIndex (4,5,6),true,(11703/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[54,
    19,
    127,
    128,
    175,
    160,
    31],⟨areaIndex (0,4,6),true,(146191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[55,
    20,
    128,
    129,
    175,
    50,
    57],⟨areaIndex (0,5,6),true,(161941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[107,
    96,
    25,
    106,
    13,
    118,
    41],⟨areaIndex (2,5,9),true,(156309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[108,
    97,
    26,
    107,
    15,
    3,
    38],⟨areaIndex (5,6,9),true,(152563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[109,
    98,
    27,
    108,
    20,
    26,
    38],⟨areaIndex (5,7,9),true,(158469/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[3,
    173,
    17],⟨areaIndex (0,3,5),true,(410413/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[174,
    162,
    13],⟨areaIndex (0,3,8),true,(171663/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,8),true,(171663/500000)⟩,
    ⟨areaIndex (0,3,5),true,(410413/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158469/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152563/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156309/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161941/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146191/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(11703/125000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 21,[175,
    162,
    17],⟨areaIndex (0,3,9),true,(32447/100000)⟩⟩,
    .regular ⟨.polynomial 44,[161,
    39,
    102],⟨areaIndex (0,4,8),true,(342261/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[166,
    165,
    18],⟨areaIndex (0,7,8),true,(35137/100000)⟩⟩,
    .regular ⟨.polynomial 24,[31,
    75,
    125],⟨areaIndex (1,2,4),true,(372619/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[32,
    154,
    25],⟨areaIndex (1,3,4),true,(200367/500000)⟩⟩,
    .regular ⟨.polynomial 26,[32,
    155,
    24],⟨areaIndex (1,3,5),true,(205057/500000)⟩⟩,
    .regular ⟨.polynomial 27,[156,
    140,
    23],⟨areaIndex (1,3,9),true,(32447/100000)⟩⟩,
    .regular ⟨.polynomial 28,[35,
    22,
    20],⟨areaIndex (1,4,7),true,(107901/250000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,4,7),true,(107901/250000)⟩,
    ⟨areaIndex (1,3,9),true,(32447/100000)⟩,
    ⟨areaIndex (1,3,5),true,(205057/500000)⟩,
    ⟨areaIndex (1,3,4),true,(200367/500000)⟩,
    ⟨areaIndex (1,2,4),true,(372619/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(35137/100000)⟩,
    ⟨areaIndex (0,4,8),true,(342261/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(32447/100000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 29,[23,
    142,
    20],⟨areaIndex (1,7,9),true,(374637/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[144,
    143,
    35],⟨areaIndex (1,8,9),true,(302053/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[44,
    130,
    111],⟨areaIndex (2,4,8),true,(39317/125000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    15,
    107],⟨areaIndex (2,5,8),true,(75569/200000)⟩⟩,
    .regular ⟨.polynomial 33,[42,
    123,
    113],⟨areaIndex (3,4,8),true,(4766/15625)⟩⟩,
    .regular ⟨.polynomial 34,[43,
    46,
    109],⟨areaIndex (3,5,8),true,(160359/500000)⟩⟩,
    .regular ⟨.polynomial 36,[110,
    17,
    40],⟨areaIndex (5,6,8),true,(22601/62500)⟩⟩,
    .regular ⟨.polynomial 37,[111,
    17,
    40],⟨areaIndex (5,7,8),true,(194517/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,7,8),true,(194517/500000)⟩,
    ⟨areaIndex (5,6,8),true,(22601/62500)⟩,
    ⟨areaIndex (3,5,8),true,(160359/500000)⟩,
    ⟨areaIndex (3,4,8),true,(4766/15625)⟩,
    ⟨areaIndex (2,5,8),true,(75569/200000)⟩,
    ⟨areaIndex (2,4,8),true,(39317/125000)⟩,
    ⟨areaIndex (1,8,9),true,(302053/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374637/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 0,[157,
    117,
    6],⟨areaIndex (1,4,9),false,(497381/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[154,
    113,
    7],⟨areaIndex (1,5,9),false,(300599/500000)⟩⟩,
    .regular ⟨.polynomial 38,[17,
    123,
    81,
    129,
    27],⟨areaIndex (0,4,9),true,(156267/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[175,
    43,
    11,
    146,
    168],⟨areaIndex (2,4,7),true,(112327/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[99,
    162,
    16,
    52,
    173],⟨areaIndex (1,2,8),true,(149781/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[177,
    29,
    12,
    148,
    136],⟨areaIndex (1,3,7),true,(4237/40000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    118,
    12,
    10,
    159],⟨areaIndex (2,8,9),true,(6427/50000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    128,
    85,
    134,
    6],⟨areaIndex (3,5,9),true,(21739/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,9),true,(21739/200000)⟩,
    ⟨areaIndex (2,8,9),true,(6427/50000)⟩,
    ⟨areaIndex (1,3,7),true,(4237/40000)⟩,
    ⟨areaIndex (1,2,8),true,(149781/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112327/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156267/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300599/500000)⟩,
    ⟨areaIndex (1,4,9),false,(497381/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 7,[166,
    132,
    46,
    11,
    127],⟨areaIndex (1,3,8),true,(151523/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[20,
    126,
    167,
    136,
    137],⟨areaIndex (1,4,9),true,(9771/50000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    127,
    16,
    13,
    167],⟨areaIndex (3,8,9),true,(29757/250000)⟩⟩,
    .regular ⟨.polynomial 10,[172,
    129,
    19,
    132,
    10],⟨areaIndex (4,5,7),true,(9809/100000)⟩⟩,
    .regular ⟨.polynomial 11,[163,
    31,
    162,
    13,
    167],⟨areaIndex (6,8,9),true,(14507/125000)⟩⟩,
    .regular ⟨.polynomial 12,[20,
    125,
    19,
    31,
    11],⟨areaIndex (7,8,9),true,(13757/100000)⟩⟩,
    .regular ⟨.polynomial 13,[50,
    138,
    157,
    17,
    155],⟨areaIndex (3,4,7),true,(137973/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[49,
    139,
    158,
    17,
    156],⟨areaIndex (3,5,7),true,(72533/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,7),true,(72533/500000)⟩,
    ⟨areaIndex (3,4,7),true,(137973/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(13757/100000)⟩,
    ⟨areaIndex (6,8,9),true,(14507/125000)⟩,
    ⟨areaIndex (4,5,7),true,(9809/100000)⟩,
    ⟨areaIndex (3,8,9),true,(29757/250000)⟩,
    ⟨areaIndex (1,4,9),true,(9771/50000)⟩,
    ⟨areaIndex (1,3,8),true,(151523/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    93] ⟨areaIndex (1,7,8),true,(87267/500000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    145] ⟨areaIndex (2,3,4),true,(3863/25000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    143] ⟨areaIndex (3,5,6),true,(38869/250000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    144] ⟨areaIndex (2,3,5),true,(162453/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[214,
    155,
    41,
    213,
    35,
    46,
    12],⟨areaIndex (3,6,9),true,(17309/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[215,
    156,
    42,
    214,
    34,
    154,
    21],⟨areaIndex (6,7,8),true,(41343/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[209,
    1,
    200,
    213,
    218,
    16,
    29],⟨areaIndex (1,6,7),true,(67783/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[207,
    52,
    203,
    45,
    39,
    26,
    147],⟨areaIndex (3,6,8),true,(157329/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,6,8),true,(157329/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67783/500000)⟩,
    ⟨areaIndex (6,7,8),true,(41343/250000)⟩,
    ⟨areaIndex (3,6,9),true,(17309/125000)⟩,
    ⟨areaIndex (2,3,5),true,(162453/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(38869/250000)⟩,
    ⟨areaIndex (2,3,4),true,(3863/25000)⟩,
    ⟨areaIndex (1,7,8),true,(87267/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[197,
    159,
    67,
    112,
    32,
    20,
    12],⟨areaIndex (4,6,7),true,(144857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[198,
    160,
    68,
    113,
    32,
    52,
    43],⟨areaIndex (6,7,9),true,(5843/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[183,
    143,
    32,
    16,
    198,
    22,
    159],⟨areaIndex (2,7,9),true,(99541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[180,
    28,
    178,
    70,
    122,
    7,
    169],⟨areaIndex (2,3,6),true,(1659/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[181,
    140,
    34,
    106,
    123,
    8,
    170],⟨areaIndex (2,3,9),true,(57889/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[182,
    141,
    35,
    107,
    39,
    154],⟨areaIndex (3,5,9),false,(9801/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[183,
    142,
    36,
    108,
    24,
    14,
    154],⟨areaIndex (3,7,9),true,(13749/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[108,
    18,
    181,
    182,
    229,
    45,
    28],⟨areaIndex (0,4,6),true,(146193/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,6),true,(146193/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(13749/125000)⟩,
    ⟨areaIndex (3,5,9),false,(9801/31250)⟩,
    ⟨areaIndex (2,3,9),true,(57889/500000)⟩,
    ⟨areaIndex (2,3,6),true,(1659/15625)⟩,
    ⟨areaIndex (2,7,9),true,(99541/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(5843/40000)⟩,
    ⟨areaIndex (4,6,7),true,(144857/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[160,
    149,
    21,
    159,
    49,
    218,
    104],⟨areaIndex (0,5,9),true,(20253/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[161,
    150,
    22,
    160,
    43,
    194,
    187],⟨areaIndex (1,5,9),true,(128429/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[162,
    151,
    23,
    161,
    14,
    173,
    38],⟨areaIndex (2,5,9),true,(156311/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[163,
    152,
    24,
    162,
    16,
    58,
    36],⟨areaIndex (5,6,9),true,(76283/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[164,
    153,
    25,
    163,
    20,
    24,
    36],⟨areaIndex (5,7,9),true,(6339/40000)⟩⟩,
    .regular ⟨.polynomial 42,[58,
    228,
    18],⟨areaIndex (0,3,5),true,(410417/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[229,
    217,
    14],⟨areaIndex (0,3,8),true,(343329/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[230,
    217,
    18],⟨areaIndex (0,3,9),true,(40559/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,3,9),true,(40559/125000)⟩,
    ⟨areaIndex (0,3,8),true,(343329/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(410417/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(6339/40000)⟩,
    ⟨areaIndex (5,6,9),true,(76283/500000)⟩,
    ⟨areaIndex (2,5,9),true,(156311/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(128429/500000)⟩,
    ⟨areaIndex (0,5,9),true,(20253/100000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 44,[216,
    37,
    157],⟨areaIndex (0,4,8),true,(342267/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[217,
    8,
    153],⟨areaIndex (0,5,8),true,(38853/100000)⟩⟩,
    .regular ⟨.polynomial 23,[222,
    221,
    20],⟨areaIndex (0,7,8),true,(87843/250000)⟩⟩,
    .regular ⟨.polynomial 26,[86,
    209,
    24],⟨areaIndex (1,3,5),true,(205059/500000)⟩⟩,
    .regular ⟨.polynomial 27,[210,
    194,
    23],⟨areaIndex (1,3,9),true,(40559/125000)⟩⟩,
    .regular ⟨.polynomial 28,[89,
    22,
    20],⟨areaIndex (1,4,7),true,(53951/125000)⟩⟩,
    .regular ⟨.polynomial 29,[23,
    196,
    20],⟨areaIndex (1,7,9),true,(374641/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[198,
    197,
    34],⟨areaIndex (1,8,9),true,(37757/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,8,9),true,(37757/125000)⟩,
    ⟨areaIndex (1,7,9),true,(374641/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(53951/125000)⟩,
    ⟨areaIndex (1,3,9),true,(40559/125000)⟩,
    ⟨areaIndex (1,3,5),true,(205059/500000)⟩,
    ⟨areaIndex (0,7,8),true,(87843/250000)⟩,
    ⟨areaIndex (0,5,8),true,(38853/100000)⟩,
    ⟨areaIndex (0,4,8),true,(342267/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 31,[41,
    184,
    165],⟨areaIndex (2,4,8),true,(15727/50000)⟩⟩,
    .regular ⟨.polynomial 32,[42,
    14,
    161],⟨areaIndex (2,5,8),true,(377851/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[39,
    177,
    167],⟨areaIndex (3,4,8),true,(76257/250000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    43,
    163],⟨areaIndex (3,5,8),true,(320723/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[164,
    16,
    39],⟨areaIndex (5,6,8),true,(180811/500000)⟩⟩,
    .regular ⟨.polynomial 37,[165,
    16,
    39],⟨areaIndex (5,7,8),true,(77809/200000)⟩⟩,
    .regular ⟨.polynomial 0,[211,
    171,
    6],⟨areaIndex (1,4,9),false,(248689/500000)⟩⟩,
    .regular ⟨.polynomial 1,[208,
    167,
    7],⟨areaIndex (1,5,9),false,(120239/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,5,9),false,(120239/200000)⟩,
    ⟨areaIndex (1,4,9),false,(248689/500000)⟩,
    ⟨areaIndex (5,7,8),true,(77809/200000)⟩,
    ⟨areaIndex (5,6,8),true,(180811/500000)⟩,
    ⟨areaIndex (3,5,8),true,(320723/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(76257/250000)⟩,
    ⟨areaIndex (2,5,8),true,(377851/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(15727/50000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 38,[16,
    177,
    23,
    183,
    26],⟨areaIndex (0,4,9),true,(156269/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[229,
    42,
    11,
    200,
    222],⟨areaIndex (2,4,7),true,(14041/125000)⟩⟩,
    .regular ⟨.polynomial 3,[153,
    216,
    70,
    49,
    227],⟨areaIndex (1,2,8),true,(74891/500000)⟩⟩,
    .regular ⟨.polynomial 4,[231,
    28,
    12,
    202,
    190],⟨areaIndex (1,3,7),true,(52963/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    172,
    12,
    10,
    213],⟨areaIndex (2,8,9),true,(128543/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    182,
    27,
    188,
    6],⟨areaIndex (3,5,9),true,(108697/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[220,
    186,
    45,
    11,
    181],⟨areaIndex (1,3,8),true,(6061/40000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    180,
    15,
    12,
    220],⟨areaIndex (3,8,9),true,(119031/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,8,9),true,(119031/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(6061/40000)⟩,
    ⟨areaIndex (3,5,9),true,(108697/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128543/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52963/500000)⟩,
    ⟨areaIndex (1,2,8),true,(74891/500000)⟩,
    ⟨areaIndex (2,4,7),true,(14041/125000)⟩,
    ⟨areaIndex (0,4,9),true,(156269/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 10,[225,
    182,
    18,
    185,
    9],⟨areaIndex (4,5,7),true,(98091/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[216,
    29,
    215,
    12,
    220],⟨areaIndex (6,8,9),true,(58029/500000)⟩⟩,
    .regular ⟨.polynomial 12,[19,
    178,
    18,
    29,
    10],⟨areaIndex (7,8,9),true,(5503/40000)⟩⟩,
    .regular ⟨.polynomial 13,[49,
    191,
    210,
    16,
    208],⟨areaIndex (3,4,7),true,(5519/40000)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    192,
    211,
    16,
    209],⟨areaIndex (3,5,7),true,(145069/1000000)⟩⟩,
    .support 45 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [45,
    210] ⟨areaIndex (2,6,8),true,(109691/1000000)⟩,
    .support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    147] ⟨areaIndex (1,7,8),true,(21817/125000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    199] ⟨areaIndex (2,3,4),true,(77261/500000)⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,4),true,(77261/500000)⟩,
    ⟨areaIndex (1,7,8),true,(21817/125000)⟩,
    ⟨areaIndex (2,6,8),true,(109691/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(145069/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(5519/40000)⟩,
    ⟨areaIndex (7,8,9),true,(5503/40000)⟩,
    ⟨areaIndex (6,8,9),true,(58029/500000)⟩,
    ⟨areaIndex (4,5,7),true,(98091/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    197] ⟨areaIndex (3,5,6),true,(77739/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    198] ⟨areaIndex (2,3,5),true,(20307/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[268,
    209,
    95,
    267,
    34,
    45,
    12],⟨areaIndex (3,6,9),true,(69237/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[269,
    210,
    96,
    268,
    32,
    208,
    21],⟨areaIndex (6,7,8),true,(82687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[263,
    1,
    254,
    267,
    272,
    16,
    29],⟨areaIndex (1,6,7),true,(135567/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[261,
    52,
    257,
    45,
    38,
    26,
    201],⟨areaIndex (3,6,8),true,(157331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[251,
    213,
    121,
    166,
    32,
    20,
    13],⟨areaIndex (4,6,7),true,(144859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[252,
    214,
    122,
    167,
    32,
    52,
    42],⟨areaIndex (6,7,9),true,(146077/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (6,7,9),true,(146077/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144859/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157331/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135567/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82687/500000)⟩,
    ⟨areaIndex (3,6,9),true,(69237/500000)⟩,
    ⟨areaIndex (2,3,5),true,(20307/125000)⟩,
    ⟨areaIndex (3,5,6),true,(77739/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[247,
    7,
    123,
    246,
    70,
    207,
    201],⟨areaIndex (4,6,9),true,(54809/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[234,
    193,
    33,
    47,
    176,
    7,
    223],⟨areaIndex (2,3,9),true,(115779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[235,
    194,
    34,
    48,
    38,
    207],⟨areaIndex (3,5,9),false,(31363/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[236,
    195,
    35,
    49,
    23,
    14,
    207],⟨areaIndex (3,7,9),true,(109993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[161,
    18,
    234,
    235,
    282,
    43,
    27],⟨areaIndex (0,4,6),true,(73097/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[162,
    19,
    235,
    236,
    282,
    43,
    52],⟨areaIndex (0,5,6),true,(80971/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[214,
    203,
    22,
    213,
    48,
    272,
    44],⟨areaIndex (0,5,9),true,(202531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[215,
    204,
    23,
    214,
    43,
    248,
    241],⟨areaIndex (1,5,9),true,(256859/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,5,9),true,(256859/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(202531/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80971/500000)⟩,
    ⟨areaIndex (0,4,6),true,(73097/500000)⟩,
    ⟨areaIndex (3,7,9),true,(109993/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(31363/100000)⟩,
    ⟨areaIndex (2,3,9),true,(115779/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54809/500000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[216,
    205,
    24,
    215,
    25,
    245],⟨areaIndex (1,8,9),false,(546407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[217,
    206,
    25,
    216,
    15,
    228,
    39],⟨areaIndex (2,5,9),true,(156313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[218,
    207,
    26,
    217,
    62,
    228,
    20],⟨areaIndex (2,6,9),true,(98337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[219,
    208,
    27,
    218,
    18,
    114,
    38],⟨areaIndex (5,6,9),true,(152567/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[220,
    209,
    28,
    219,
    23,
    27,
    38],⟨areaIndex (5,7,9),true,(79239/500000)⟩⟩,
    .regular ⟨.polynomial 42,[7,
    284,
    20],⟨areaIndex (0,3,5),true,(20521/50000)⟩⟩,
    .regular ⟨.polynomial 43,[285,
    273,
    16],⟨areaIndex (0,3,8),true,(343331/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[286,
    273,
    20],⟨areaIndex (0,3,9),true,(162237/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,9),true,(162237/500000)⟩,
    ⟨areaIndex (0,3,8),true,(343331/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(20521/50000)⟩,
    ⟨areaIndex (5,7,9),true,(79239/500000)⟩,
    ⟨areaIndex (5,6,9),true,(152567/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98337/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156313/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546407/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 44,[272,
    39,
    213],⟨areaIndex (0,4,8),true,(342269/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[273,
    10,
    209],⟨areaIndex (0,5,8),true,(388531/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[278,
    277,
    22],⟨areaIndex (0,7,8),true,(175687/500000)⟩⟩,
    .regular ⟨.polynomial 46,[187,
    249,
    8],⟨areaIndex (1,2,9),true,(319771/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[143,
    266,
    27],⟨areaIndex (1,3,5),true,(10253/25000)⟩⟩,
    .regular ⟨.polynomial 27,[267,
    251,
    26],⟨areaIndex (1,3,9),true,(162237/500000)⟩⟩,
    .regular ⟨.polynomial 28,[146,
    25,
    23],⟨areaIndex (1,4,7),true,(431611/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[26,
    253,
    23],⟨areaIndex (1,7,9),true,(93661/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,7,9),true,(93661/250000)⟩,
    ⟨areaIndex (1,4,7),true,(431611/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(162237/500000)⟩,
    ⟨areaIndex (1,3,5),true,(10253/25000)⟩,
    ⟨areaIndex (1,2,9),true,(319771/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(175687/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388531/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(342269/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 30,[255,
    254,
    38],⟨areaIndex (1,8,9),true,(151029/500000)⟩⟩,
    .regular ⟨.polynomial 31,[44,
    241,
    222],⟨areaIndex (2,4,8),true,(314543/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    16,
    218],⟨areaIndex (2,5,8),true,(5904/15625)⟩⟩,
    .regular ⟨.polynomial 33,[43,
    234,
    224],⟨areaIndex (3,4,8),true,(305031/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[44,
    46,
    220],⟨areaIndex (3,5,8),true,(40091/125000)⟩⟩,
    .regular ⟨.polynomial 36,[221,
    17,
    43],⟨areaIndex (5,6,8),true,(2893/8000)⟩⟩,
    .regular ⟨.polynomial 37,[222,
    17,
    43],⟨areaIndex (5,7,8),true,(389053/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[268,
    228,
    6],⟨areaIndex (1,4,9),false,(15543/31250)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,4,9),false,(15543/31250)⟩,
    ⟨areaIndex (5,7,8),true,(389053/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(2893/8000)⟩,
    ⟨areaIndex (3,5,8),true,(40091/125000)⟩,
    ⟨areaIndex (3,4,8),true,(305031/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(5904/15625)⟩,
    ⟨areaIndex (2,4,8),true,(314543/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(151029/500000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 1,[265,
    224,
    7],⟨areaIndex (1,5,9),false,(601193/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[17,
    234,
    26,
    240,
    30],⟨areaIndex (0,4,9),true,(156271/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[286,
    46,
    11,
    257,
    279],⟨areaIndex (2,4,7),true,(112329/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[210,
    273,
    127,
    52,
    284],⟨areaIndex (1,2,8),true,(149783/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[288,
    32,
    12,
    259,
    247],⟨areaIndex (1,3,7),true,(105927/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    229,
    12,
    10,
    270],⟨areaIndex (2,8,9),true,(64273/500000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    239,
    30,
    245,
    6],⟨areaIndex (3,5,9),true,(54349/500000)⟩⟩,
    .regular ⟨.polynomial 7,[277,
    243,
    48,
    11,
    238],⟨areaIndex (1,3,8),true,(75763/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,3,8),true,(75763/500000)⟩,
    ⟨areaIndex (3,5,9),true,(54349/500000)⟩,
    ⟨areaIndex (2,8,9),true,(64273/500000)⟩,
    ⟨areaIndex (1,3,7),true,(105927/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149783/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112329/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156271/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601193/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 9,[0,
    237,
    15,
    12,
    277],⟨areaIndex (3,8,9),true,(14879/125000)⟩⟩,
    .regular ⟨.polynomial 10,[282,
    239,
    18,
    242,
    9],⟨areaIndex (4,5,7),true,(24523/250000)⟩⟩,
    .regular ⟨.polynomial 39,[280,
    272,
    112,
    273,
    33],⟨areaIndex (1,4,6),true,(75593/500000)⟩⟩,
    .regular ⟨.polynomial 40,[277,
    273,
    35,
    274,
    34],⟨areaIndex (1,5,6),true,(161643/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[275,
    32,
    274,
    14,
    279],⟨areaIndex (6,8,9),true,(116059/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[21,
    237,
    20,
    32,
    12],⟨areaIndex (7,8,9),true,(68789/500000)⟩⟩,
    .regular ⟨.polynomial 13,[54,
    250,
    269,
    18,
    267],⟨areaIndex (3,4,7),true,(17247/125000)⟩⟩,
    .regular ⟨.polynomial 14,[53,
    251,
    270,
    18,
    268],⟨areaIndex (3,5,7),true,(145071/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,5,7),true,(145071/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(17247/125000)⟩,
    ⟨areaIndex (7,8,9),true,(68789/500000)⟩,
    ⟨areaIndex (6,8,9),true,(116059/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161643/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75593/500000)⟩,
    ⟨areaIndex (4,5,7),true,(24523/250000)⟩,
    ⟨areaIndex (3,8,9),true,(14879/125000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [28,
    290] ⟨areaIndex (1,2,3),true,(1393/12500)⟩,
    .support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [25,
    40] ⟨areaIndex (1,7,8),true,(87269/500000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [24,
    258] ⟨areaIndex (2,3,4),true,(38631/250000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [21,
    256] ⟨areaIndex (3,5,6),true,(3887/25000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [25,
    257] ⟨areaIndex (2,3,5),true,(81229/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[327,
    268,
    47,
    326,
    37,
    51,
    14],⟨areaIndex (3,6,9),true,(5539/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[328,
    269,
    48,
    327,
    35,
    267,
    23],⟨areaIndex (6,7,8),true,(1323/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[322,
    1,
    313,
    326,
    334,
    6,
    35],⟨areaIndex (1,2,6),true,(25687/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,2,6),true,(25687/200000)⟩,
    ⟨areaIndex (6,7,8),true,(1323/8000)⟩,
    ⟨areaIndex (3,6,9),true,(5539/40000)⟩,
    ⟨areaIndex (2,3,5),true,(81229/500000)⟩,
    ⟨areaIndex (3,5,6),true,(3887/25000)⟩,
    ⟨areaIndex (2,3,4),true,(38631/250000)⟩,
    ⟨areaIndex (1,7,8),true,(87269/500000)⟩,
    ⟨areaIndex (1,2,3),true,(1393/12500)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[323,
    2,
    314,
    327,
    332,
    19,
    32],⟨areaIndex (1,6,7),true,(8473/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[321,
    58,
    317,
    52,
    42,
    29,
    261],⟨areaIndex (3,6,8),true,(39333/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[311,
    273,
    14,
    2,
    35,
    23,
    16],⟨areaIndex (4,6,7),true,(7243/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[312,
    274,
    15,
    3,
    35,
    112,
    46],⟨areaIndex (6,7,9),true,(73039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[297,
    257,
    35,
    130,
    312,
    25,
    273],⟨areaIndex (2,7,9),true,(49771/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[294,
    31,
    292,
    17,
    12,
    8,
    283],⟨areaIndex (2,3,6),true,(106177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[295,
    254,
    37,
    54,
    41,
    267],⟨areaIndex (3,5,9),false,(313629/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[296,
    255,
    38,
    55,
    26,
    15,
    267],⟨areaIndex (3,7,9),true,(54997/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,7,9),true,(54997/500000)⟩,
    ⟨areaIndex (3,5,9),false,(313629/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106177/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(49771/500000)⟩,
    ⟨areaIndex (6,7,9),true,(73039/500000)⟩,
    ⟨areaIndex (4,6,7),true,(7243/50000)⟩,
    ⟨areaIndex (3,6,8),true,(39333/250000)⟩,
    ⟨areaIndex (1,6,7),true,(8473/62500)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[55,
    19,
    294,
    295,
    342,
    47,
    30],⟨areaIndex (0,4,6),true,(29239/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[273,
    262,
    24,
    272,
    51,
    331,
    47],⟨areaIndex (0,5,9),true,(50633/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[274,
    263,
    25,
    273,
    13,
    285,
    39],⟨areaIndex (2,5,9),true,(78157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[275,
    264,
    26,
    274,
    15,
    170,
    37],⟨areaIndex (5,6,9),true,(19071/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[276,
    265,
    27,
    275,
    20,
    26,
    37],⟨areaIndex (5,7,9),true,(1981/12500)⟩⟩,
    .regular ⟨.polynomial 43,[340,
    328,
    11],⟨areaIndex (0,3,8),true,(85833/250000)⟩⟩,
    .regular ⟨.polynomial 21,[341,
    328,
    16],⟨areaIndex (0,3,9),true,(12979/40000)⟩⟩,
    .regular ⟨.polynomial 22,[327,
    5,
    263],⟨areaIndex (0,5,8),true,(97133/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,8),true,(97133/250000)⟩,
    ⟨areaIndex (0,3,9),true,(12979/40000)⟩,
    ⟨areaIndex (0,3,8),true,(85833/250000)⟩,
    ⟨areaIndex (5,7,9),true,(1981/12500)⟩,
    ⟨areaIndex (5,6,9),true,(19071/125000)⟩,
    ⟨areaIndex (2,5,9),true,(78157/500000)⟩,
    ⟨areaIndex (0,5,9),true,(50633/250000)⟩,
    ⟨areaIndex (0,4,6),true,(29239/200000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 23,[332,
    331,
    17],⟨areaIndex (0,7,8),true,(2811/8000)⟩⟩,
    .regular ⟨.polynomial 24,[30,
    17,
    291],⟨areaIndex (1,2,4),true,(372621/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[30,
    320,
    22],⟨areaIndex (1,3,5),true,(410123/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[321,
    305,
    21],⟨areaIndex (1,3,9),true,(12979/40000)⟩⟩,
    .regular ⟨.polynomial 28,[33,
    19,
    17],⟨areaIndex (1,4,7),true,(215807/500000)⟩⟩,
    .regular ⟨.polynomial 29,[20,
    307,
    17],⟨areaIndex (1,7,9),true,(187323/500000)⟩⟩,
    .regular ⟨.polynomial 30,[309,
    308,
    33],⟨areaIndex (1,8,9),true,(302059/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    12,
    271],⟨areaIndex (2,5,8),true,(18893/50000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,5,8),true,(18893/50000)⟩,
    ⟨areaIndex (1,8,9),true,(302059/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(187323/500000)⟩,
    ⟨areaIndex (1,4,7),true,(215807/500000)⟩,
    ⟨areaIndex (1,3,9),true,(12979/40000)⟩,
    ⟨areaIndex (1,3,5),true,(410123/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372621/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(2811/8000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 33,[39,
    287,
    277],⟨areaIndex (3,4,8),true,(38129/125000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    42,
    273],⟨areaIndex (3,5,8),true,(32073/100000)⟩⟩,
    .regular ⟨.polynomial 36,[274,
    14,
    37],⟨areaIndex (5,6,8),true,(361627/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[275,
    14,
    37],⟨areaIndex (5,7,8),true,(194529/500000)⟩⟩,
    .regular ⟨.polynomial 0,[321,
    281,
    5],⟨areaIndex (1,4,9),false,(3979/8000)⟩⟩,
    .regular ⟨.polynomial 1,[318,
    277,
    6],⟨areaIndex (1,5,9),false,(75149/125000)⟩⟩,
    .regular ⟨.polynomial 38,[15,
    287,
    20,
    293,
    23],⟨areaIndex (0,4,9),true,(9767/62500)⟩⟩,
    .regular ⟨.polynomial 2,[339,
    40,
    10,
    310,
    332],⟨areaIndex (2,4,7),true,(11233/100000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,4,7),true,(11233/100000)⟩,
    ⟨areaIndex (0,4,9),true,(9767/62500)⟩,
    ⟨areaIndex (1,5,9),false,(75149/125000)⟩,
    ⟨areaIndex (1,4,9),false,(3979/8000)⟩,
    ⟨areaIndex (5,7,8),true,(194529/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361627/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(32073/100000)⟩,
    ⟨areaIndex (3,4,8),true,(38129/125000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 3,[39,
    326,
    14,
    48,
    337],⟨areaIndex (1,2,8),true,(18723/125000)⟩⟩,
    .regular ⟨.polynomial 4,[341,
    25,
    11,
    312,
    300],⟨areaIndex (1,3,7),true,(13241/125000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    282,
    11,
    10,
    323],⟨areaIndex (2,8,9),true,(128547/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[329,
    295,
    41,
    10,
    290],⟨areaIndex (1,3,8),true,(151527/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    289,
    13,
    11,
    329],⟨areaIndex (3,8,9),true,(119033/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[334,
    291,
    16,
    294,
    8],⟨areaIndex (4,5,7),true,(98093/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[325,
    26,
    324,
    11,
    329],⟨areaIndex (6,8,9),true,(5803/50000)⟩⟩,
    .regular ⟨.polynomial 12,[17,
    287,
    16,
    26,
    9],⟨areaIndex (7,8,9),true,(6879/50000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (7,8,9),true,(6879/50000)⟩,
    ⟨areaIndex (6,8,9),true,(5803/50000)⟩,
    ⟨areaIndex (4,5,7),true,(98093/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(119033/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151527/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128547/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(13241/125000)⟩,
    ⟨areaIndex (1,2,8),true,(18723/125000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 13,[45,
    300,
    319,
    15,
    317],⟨areaIndex (3,4,7),true,(137977/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[44,
    301,
    320,
    15,
    318],⟨areaIndex (3,5,7),true,(9067/62500)⟩⟩,
    .support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [20,
    89] ⟨areaIndex (1,7,8),true,(174539/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [19,
    304] ⟨areaIndex (2,3,5),true,(8123/50000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[374,
    315,
    94,
    373,
    27,
    313,
    16],⟨areaIndex (6,7,8),true,(2584/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[365,
    42,
    361,
    36,
    31,
    20,
    305],⟨areaIndex (3,6,8),true,(157333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[355,
    317,
    58,
    46,
    25,
    14,
    8],⟨areaIndex (4,6,7),true,(144861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[356,
    318,
    59,
    47,
    25,
    42,
    34],⟨areaIndex (6,7,9),true,(146079/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (6,7,9),true,(146079/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144861/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157333/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(2584/15625)⟩,
    ⟨areaIndex (2,3,5),true,(8123/50000)⟩,
    ⟨areaIndex (1,7,8),true,(174539/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(9067/62500)⟩,
    ⟨areaIndex (3,4,7),true,(137977/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[337,
    296,
    25,
    96,
    55,
    4,
    326],⟨areaIndex (2,3,9),true,(115781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[338,
    297,
    26,
    97,
    30,
    310],⟨areaIndex (3,5,9),false,(78407/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[97,
    11,
    336,
    337,
    383,
    34,
    40],⟨areaIndex (0,5,6),true,(161943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[315,
    304,
    14,
    314,
    32,
    348,
    341],⟨areaIndex (1,5,9),true,(12843/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[316,
    305,
    15,
    315,
    8,
    327,
    28],⟨areaIndex (2,5,9),true,(31263/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[317,
    306,
    16,
    316,
    11,
    15,
    25],⟨areaIndex (5,7,9),true,(79241/500000)⟩⟩,
    .regular ⟨.polynomial 42,[3,
    381,
    58],⟨areaIndex (0,3,5),true,(410423/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[382,
    370,
    9],⟨areaIndex (0,3,8),true,(343333/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,8),true,(343333/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(410423/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(79241/500000)⟩,
    ⟨areaIndex (2,5,9),true,(31263/200000)⟩,
    ⟨areaIndex (1,5,9),true,(12843/50000)⟩,
    ⟨areaIndex (0,5,6),true,(161943/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78407/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115781/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 44,[368,
    25,
    309],⟨areaIndex (0,4,8),true,(5348/15625)⟩⟩,
    .regular ⟨.polynomial 23,[373,
    372,
    12],⟨areaIndex (0,7,8),true,(21961/62500)⟩⟩,
    .regular ⟨.polynomial 28,[71,
    57,
    11],⟨areaIndex (1,4,7),true,(86323/200000)⟩⟩,
    .regular ⟨.polynomial 29,[58,
    345,
    11],⟨areaIndex (1,7,9),true,(374647/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[347,
    346,
    21],⟨areaIndex (1,8,9),true,(15103/50000)⟩⟩,
    .regular ⟨.polynomial 32,[26,
    8,
    309],⟨areaIndex (2,5,8),true,(188931/500000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    325,
    315],⟨areaIndex (3,4,8),true,(305033/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[26,
    80,
    311],⟨areaIndex (3,5,8),true,(320731/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,5,8),true,(320731/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(305033/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(188931/500000)⟩,
    ⟨areaIndex (1,8,9),true,(15103/50000)⟩,
    ⟨areaIndex (1,7,9),true,(374647/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(86323/200000)⟩,
    ⟨areaIndex (0,7,8),true,(21961/62500)⟩,
    ⟨areaIndex (0,4,8),true,(5348/15625)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 36,[312,
    52,
    25],⟨areaIndex (5,6,8),true,(90407/250000)⟩⟩,
    .regular ⟨.polynomial 37,[313,
    11,
    25],⟨areaIndex (5,7,8),true,(194531/500000)⟩⟩,
    .regular ⟨.polynomial 0,[359,
    319,
    5],⟨areaIndex (1,4,9),false,(248687/500000)⟩⟩,
    .regular ⟨.polynomial 1,[356,
    315,
    6],⟨areaIndex (1,5,9),false,(601191/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[53,
    325,
    58,
    331,
    18],⟨areaIndex (0,4,9),true,(156273/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[377,
    28,
    10,
    348,
    370],⟨areaIndex (2,4,7),true,(112331/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[77,
    364,
    52,
    34,
    375],⟨areaIndex (1,2,8),true,(29957/200000)⟩⟩,
    .regular ⟨.polynomial 5,[0,
    319,
    10,
    9,
    360],⟨areaIndex (2,8,9),true,(32137/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,8,9),true,(32137/250000)⟩,
    ⟨areaIndex (1,2,8),true,(29957/200000)⟩,
    ⟨areaIndex (2,4,7),true,(112331/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156273/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601191/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(248687/500000)⟩,
    ⟨areaIndex (5,7,8),true,(194531/500000)⟩,
    ⟨areaIndex (5,6,8),true,(90407/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 6,[52,
    329,
    20,
    335,
    5],⟨areaIndex (3,5,9),true,(108699/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[367,
    333,
    30,
    10,
    328],⟨areaIndex (1,3,8),true,(18941/125000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    327,
    13,
    11,
    367],⟨areaIndex (3,8,9),true,(59517/500000)⟩⟩,
    .regular ⟨.polynomial 12,[15,
    323,
    14,
    21,
    7],⟨areaIndex (7,8,9),true,(68791/500000)⟩⟩,
    .regular ⟨.polynomial 14,[32,
    336,
    355,
    12,
    353],⟨areaIndex (3,5,7),true,(145073/1000000)⟩⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [12,
    338] ⟨areaIndex (3,5,6),true,(155481/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [16,
    339] ⟨areaIndex (2,3,5),true,(162461/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[409,
    350,
    28,
    408,
    64,
    30,
    6],⟨areaIndex (3,6,9),true,(34619/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,9),true,(34619/250000)⟩,
    ⟨areaIndex (2,3,5),true,(162461/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155481/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(145073/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(68791/500000)⟩,
    ⟨areaIndex (3,8,9),true,(59517/500000)⟩,
    ⟨areaIndex (1,3,8),true,(18941/125000)⟩,
    ⟨areaIndex (3,5,9),true,(108699/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[410,
    351,
    29,
    409,
    22,
    349,
    14],⟨areaIndex (6,7,8),true,(165377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[390,
    352,
    93,
    81,
    22,
    11,
    43],⟨areaIndex (4,6,7),true,(72431/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[391,
    353,
    94,
    82,
    22,
    77,
    28],⟨areaIndex (6,7,9),true,(913/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[372,
    331,
    22,
    31,
    64,
    344],⟨areaIndex (3,5,9),false,(313627/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[373,
    332,
    23,
    32,
    50,
    7,
    344],⟨areaIndex (3,7,9),true,(21999/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[132,
    46,
    371,
    372,
    419,
    28,
    16],⟨areaIndex (0,4,6),true,(36549/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[350,
    339,
    11,
    349,
    31,
    408,
    70],⟨areaIndex (0,5,9),true,(202533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[351,
    340,
    12,
    350,
    8,
    362,
    25],⟨areaIndex (2,5,9),true,(39079/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,5,9),true,(39079/250000)⟩,
    ⟨areaIndex (0,5,9),true,(202533/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(36549/250000)⟩,
    ⟨areaIndex (3,7,9),true,(21999/200000)⟩,
    ⟨areaIndex (3,5,9),false,(313627/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(913/6250)⟩,
    ⟨areaIndex (4,6,7),true,(72431/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165377/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[352,
    341,
    13,
    351,
    10,
    247,
    23],⟨areaIndex (5,6,9),true,(152569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[353,
    342,
    14,
    352,
    12,
    51,
    23],⟨areaIndex (5,7,9),true,(158483/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[417,
    404,
    10],⟨areaIndex (0,3,9),true,(81119/250000)⟩⟩,
    .regular ⟨.polynomial 22,[403,
    4,
    339],⟨areaIndex (0,5,8),true,(388533/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[408,
    407,
    11],⟨areaIndex (0,7,8),true,(351377/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[395,
    379,
    13],⟨areaIndex (1,3,9),true,(81119/250000)⟩⟩,
    .regular ⟨.polynomial 28,[107,
    93,
    12],⟨areaIndex (1,4,7),true,(6744/15625)⟩⟩,
    .regular ⟨.polynomial 29,[94,
    381,
    12],⟨areaIndex (1,7,9),true,(46831/125000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,7,9),true,(46831/125000)⟩,
    ⟨areaIndex (1,4,7),true,(6744/15625)⟩,
    ⟨areaIndex (1,3,9),true,(81119/250000)⟩,
    ⟨areaIndex (0,7,8),true,(351377/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388533/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(81119/250000)⟩,
    ⟨areaIndex (5,7,9),true,(158483/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152569/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 32,[24,
    8,
    344],⟨areaIndex (2,5,8),true,(47233/125000)⟩⟩,
    .regular ⟨.polynomial 33,[22,
    360,
    350],⟨areaIndex (3,4,8),true,(152517/500000)⟩⟩,
    .regular ⟨.polynomial 34,[23,
    25,
    346],⟨areaIndex (3,5,8),true,(320733/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[347,
    10,
    60],⟨areaIndex (5,6,8),true,(361629/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[348,
    10,
    24],⟨areaIndex (5,7,8),true,(77813/200000)⟩⟩,
    .regular ⟨.polynomial 38,[10,
    358,
    14,
    364,
    17],⟨areaIndex (0,4,9),true,(78137/500000)⟩⟩,
    .regular ⟨.polynomial 5,[31,
    350,
    41,
    5,
    391],⟨areaIndex (2,8,9),true,(128549/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[390,
    14,
    389,
    3,
    394],⟨areaIndex (6,8,9),true,(116061/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (6,8,9),true,(116061/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128549/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(78137/500000)⟩,
    ⟨areaIndex (5,7,8),true,(77813/200000)⟩,
    ⟨areaIndex (5,6,8),true,(361629/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(320733/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(152517/500000)⟩,
    ⟨areaIndex (2,5,8),true,(47233/125000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 14,[25,
    364,
    383,
    5,
    381],⟨areaIndex (3,5,7),true,(72537/500000)⟩⟩,
    .support 41 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [9,
    152] ⟨areaIndex (1,7,8),true,(8727/50000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[426,
    24,
    422,
    20,
    50,
    8,
    366],⟨areaIndex (3,6,8),true,(78667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[371,
    360,
    32,
    370,
    2,
    69,
    6],⟨areaIndex (5,7,9),true,(39621/250000)⟩⟩,
    .regular ⟨.polynomial 43,[435,
    423,
    1],⟨areaIndex (0,3,8),true,(171667/500000)⟩⟩,
    .regular ⟨.polynomial 44,[421,
    7,
    362],⟨areaIndex (0,4,8),true,(171137/500000)⟩⟩,
    .regular ⟨.polynomial 30,[397,
    396,
    6],⟨areaIndex (1,8,9),true,(302061/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[8,
    383,
    364],⟨areaIndex (2,4,8),true,(314549/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,4,8),true,(314549/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302061/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(171137/500000)⟩,
    ⟨areaIndex (0,3,8),true,(171667/500000)⟩,
    ⟨areaIndex (5,7,9),true,(39621/250000)⟩,
    ⟨areaIndex (3,6,8),true,(78667/500000)⟩,
    ⟨areaIndex (1,7,8),true,(8727/50000)⟩,
    ⟨areaIndex (3,5,7),true,(72537/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 32,[9,
    24,
    360],⟨areaIndex (2,5,8),true,(75573/200000)⟩⟩,
    .regular ⟨.polynomial 35,[366,
    168,
    9],⟨areaIndex (4,6,8),true,(318679/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[362,
    25,
    10],⟨areaIndex (5,6,8),true,(36163/100000)⟩⟩,
    .regular ⟨.polynomial 1,[404,
    363,
    4],⟨areaIndex (1,5,9),false,(60119/100000)⟩⟩,
    .regular ⟨.polynomial 5,[45,
    364,
    5,
    3,
    405],⟨areaIndex (2,8,9),true,(2571/20000)⟩⟩,
    .regular ⟨.polynomial 7,[411,
    377,
    11,
    19,
    372],⟨areaIndex (1,3,8),true,(151529/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    371,
    7,
    20,
    411],⟨areaIndex (3,8,9),true,(23807/200000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    367,
    8,
    11,
    3],⟨areaIndex (7,8,9),true,(137583/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (7,8,9),true,(137583/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(23807/200000)⟩,
    ⟨areaIndex (1,3,8),true,(151529/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(2571/20000)⟩,
    ⟨areaIndex (1,5,9),false,(60119/100000)⟩,
    ⟨areaIndex (5,6,8),true,(36163/100000)⟩,
    ⟨areaIndex (4,6,8),true,(318679/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(75573/200000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.support 45 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [13,
    397] ⟨areaIndex (2,6,8),true,(21939/200000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [7,
    385] ⟨areaIndex (3,4,6),true,(39139/250000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    386] ⟨areaIndex (2,3,4),true,(154527/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [8,
    384] ⟨areaIndex (3,5,6),true,(77741/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    385] ⟨areaIndex (2,3,5),true,(81231/500000)⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[414,
    373,
    14,
    73,
    132,
    0,
    403],⟨areaIndex (2,3,9),true,(57891/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[390,
    379,
    7,
    389,
    1,
    401,
    13],⟨areaIndex (2,5,9),true,(156317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[391,
    380,
    8,
    390,
    121,
    401,
    6],⟨areaIndex (2,6,9),true,(49169/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,6,9),true,(49169/500000)⟩,
    ⟨areaIndex (2,5,9),true,(156317/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57891/500000)⟩,
    ⟨areaIndex (2,3,5),true,(81231/500000)⟩,
    ⟨areaIndex (3,5,6),true,(77741/500000)⟩,
    ⟨areaIndex (2,3,4),true,(154527/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(39139/250000)⟩,
    ⟨areaIndex (2,6,8),true,(21939/200000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 42,[77,
    455,
    4],⟨areaIndex (0,3,5),true,(16417/40000)⟩⟩,
    .regular ⟨.polynomial 46,[129,
    415,
    1],⟨areaIndex (1,2,9),true,(319773/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[143,
    432,
    8],⟨areaIndex (1,3,4),true,(200371/500000)⟩⟩,
    .regular ⟨.polynomial 26,[143,
    433,
    7],⟨areaIndex (1,3,5),true,(3281/8000)⟩⟩,
    .regular ⟨.polynomial 32,[15,
    5,
    380],⟨areaIndex (2,5,8),true,(377867/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[14,
    396,
    386],⟨areaIndex (3,4,8),true,(61007/200000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    61,
    382],⟨areaIndex (3,5,8),true,(160367/500000)⟩⟩,
    .regular ⟨.polynomial 37,[383,
    27,
    15],⟨areaIndex (5,7,8),true,(389067/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (5,7,8),true,(389067/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(160367/500000)⟩,
    ⟨areaIndex (3,4,8),true,(61007/200000)⟩,
    ⟨areaIndex (2,5,8),true,(377867/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(3281/8000)⟩,
    ⟨areaIndex (1,3,4),true,(200371/500000)⟩,
    ⟨areaIndex (1,2,9),true,(319773/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(16417/40000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 13,[13,
    396,
    415,
    2,
    413],⟨areaIndex (3,4,7),true,(137979/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [4,
    398] ⟨areaIndex (2,3,5),true,(162463/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[468,
    409,
    87,
    467,
    45,
    407,
    2],⟨areaIndex (6,7,8),true,(82689/500000)⟩⟩,
    .regular ⟨.polynomial 23,[455,
    454,
    0],⟨areaIndex (0,7,8),true,(175689/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,7,8),true,(175689/500000)⟩,
    ⟨areaIndex (6,7,8),true,(82689/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162463/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(137979/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def bounds : List Endpoint := state48

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage49Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed87 S ht hg hbox hs,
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
  exact h49

theorem bound258 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,1,3),true,(26083/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound610 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,6),true,(75593/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound611 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(161643/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound618 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(1393/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound627 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,6),true,(25687/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound635 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(49771/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound667 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(372621/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound718 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(161943/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound721 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(12843/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound777 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(21999/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound779 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(36549/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound783 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(152569/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound790 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(81119/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound793 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(388533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound797 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(81119/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound798 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(6744/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound799 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(46831/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound811 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(8727/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound816 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(39621/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound817 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(171667/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(171137/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound819 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(302061/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound823 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(36163/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound828 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(151529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound829 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,8,9),true,(23807/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound833 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(154527/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound834 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,6),true,(77741/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound840 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(57891/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound848 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,9),true,(156317/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound853 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(16417/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound854 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(319773/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound855 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(200371/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound856 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(3281/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound858 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(377867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound859 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(61007/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound860 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(160367/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound862 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(389067/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound863 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(137979/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound866 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(162463/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound870 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(175689/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Areas
