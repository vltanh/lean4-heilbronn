module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 48 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Areas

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

theorem previous47 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(8905884557/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (8905884557/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(102587/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1224 S ht (previous47 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(171649/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1253 S ht (previous47 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(32443/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1167 S ht (previous47 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(64356769579/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (64356769579/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(146169/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1216 S ht (previous47 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(217549/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (217549/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(85551/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1226 S ht (previous47 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(161931/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1154 S ht (previous47 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(388511/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1227 S ht (previous47 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(351323/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1291 S ht (previous47 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(55713/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound962 S ht (previous47 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(186301/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1274 S ht (previous47 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(278308887/390625000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (278308887/390625000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(319757/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1230 S ht (previous47 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(400667/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1275 S ht (previous47 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(22311/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (22311/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(205023/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1232 S ht (previous47 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(149730411/156250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (149730411/156250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(2947662387/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (2947662387/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(2367/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1244 S ht (previous47 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(32443/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1174 S ht (previous47 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(333246329341/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (333246329341/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(215753/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1284 S ht (previous47 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(22311/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (22311/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(161629/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1047 S ht (previous47 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(51510459421/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (51510459421/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(15566848591/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (15566848591/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(256839/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1083 S ht (previous47 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(174489/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1262 S ht (previous47 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(187283/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1285 S ht (previous47 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(189510004023/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (189510004023/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(301961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1178 S ht (previous47 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(546441/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1252 S ht (previous47 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(6179/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1263 S ht (previous47 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(162403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1264 S ht (previous47 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(154887566769/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (154887566769/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(115753/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1212 S ht (previous47 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(39307/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1254 S ht (previous47 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(47217/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1255 S ht (previous47 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(12439/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1266 S ht (previous47 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(26595408231/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (26595408231/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(27581/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1246 S ht (previous47 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(76243/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1236 S ht (previous47 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(6505508313/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (6505508313/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(40079/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1237 S ht (previous47 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(291583/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (291583/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(78649/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1249 S ht (previous47 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(27489/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1250 S ht (previous47 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93619/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound991 S ht (previous47 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(144787/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1279 S ht (previous47 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(159283/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1183 S ht (previous47 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(4853735739/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (4853735739/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(361487/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1185 S ht (previous47 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(76263/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1160 S ht (previous47 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(77771/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1289 S ht (previous47 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(158399/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage47Areas.bound1281 S ht (previous47 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage48Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(158399/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(77771/200000)⟩,
    ⟨areaIndex (5,6,9),true,(76263/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361487/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4853735739/6250000000)⟩,
    ⟨areaIndex (4,6,8),true,(159283/500000)⟩,
    ⟨areaIndex (4,6,7),true,(144787/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93619/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(27489/250000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(78649/500000)⟩,
    ⟨areaIndex (3,5,8),false,(291583/500000)⟩,
    ⟨areaIndex (3,5,8),true,(40079/125000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(6505508313/12500000000)⟩,
    ⟨areaIndex (3,4,8),true,(76243/250000)⟩,
    ⟨areaIndex (3,4,7),true,(27581/200000)⟩,
    ⟨areaIndex (2,7,9),false,(26595408231/62500000000)⟩,
    ⟨areaIndex (2,7,9),true,(12439/125000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(47217/125000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(39307/125000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(115753/1000000)⟩,
    ⟨areaIndex (2,3,8),false,(154887566769/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(162403/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(6179/40000)⟩,
    ⟨areaIndex (1,8,9),false,(546441/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301961/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(189510004023/250000000000)⟩,
    ⟨areaIndex (1,7,9),true,(187283/500000)⟩,
    ⟨areaIndex (1,7,8),true,(174489/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(256839/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(15566848591/15625000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(51510459421/125000000000)⟩,
    ⟨areaIndex (1,5,6),true,(161629/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(22311/25000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(215753/500000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(333246329341/500000000000)⟩,
    ⟨areaIndex (1,3,9),true,(32443/100000)⟩,
    ⟨areaIndex (1,3,8),true,(2367/15625)⟩,
    ⟨areaIndex (1,3,7),false,(2947662387/6250000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(149730411/156250000)⟩,
    ⟨areaIndex (1,3,5),true,(205023/500000)⟩,
    ⟨areaIndex (1,3,4),false,(22311/25000)⟩,
    ⟨areaIndex (1,3,4),true,(400667/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319757/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(278308887/390625000)⟩,
    ⟨areaIndex (1,2,4),true,(186301/500000)⟩,
    ⟨areaIndex (1,2,3),true,(55713/500000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(351323/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(388511/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161931/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(85551/250000)⟩,
    ⟨areaIndex (0,4,7),false,(217549/250000)⟩,
    ⟨areaIndex (0,4,6),true,(146169/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(64356769579/100000000000)⟩,
    ⟨areaIndex (0,3,9),true,(32443/100000)⟩,
    ⟨areaIndex (0,3,8),true,(171649/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(102587/250000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(8905884557/12500000000)⟩,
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[48,
    5,
    37],⟨areaIndex (1,4,9),false,(497479/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[45,
    1,
    38],⟨areaIndex (1,5,9),false,(300659/500000)⟩⟩,
    .regular ⟨.polynomial 2,[64,
    22,
    52,
    35,
    57],⟨areaIndex (2,4,7),true,(56141/500000)⟩⟩,
    .regular ⟨.polynomial 3,[68,
    52,
    67,
    57,
    62],⟨areaIndex (1,2,8),true,(149753/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[66,
    16,
    43,
    37,
    25],⟨areaIndex (1,3,7),true,(105893/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    42,
    29,
    49],⟨areaIndex (2,8,9),true,(64233/500000)⟩⟩,
    .regular ⟨.polynomial 6,[59,
    16,
    49,
    23,
    5],⟨areaIndex (3,5,9),true,(108663/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[56,
    20,
    47,
    26,
    14],⟨areaIndex (1,3,8),true,(151493/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(151493/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108663/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(64233/500000)⟩,
    ⟨areaIndex (1,3,7),true,(105893/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149753/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(56141/500000)⟩,
    ⟨areaIndex (1,5,9),false,(300659/500000)⟩,
    ⟨areaIndex (1,4,9),false,(497479/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[68,
    13,
    57,
    25,
    26],⟨areaIndex (1,4,9),true,(39081/200000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    14,
    46,
    28,
    57],⟨areaIndex (3,8,9),true,(4759/40000)⟩⟩,
    .regular ⟨.polynomial 10,[61,
    16,
    60,
    20,
    9],⟨areaIndex (4,5,7),true,(24513/250000)⟩⟩,
    .regular ⟨.polynomial 11,[60,
    52,
    2,
    53,
    47],⟨areaIndex (1,4,6),true,(75587/500000)⟩⟩,
    .regular ⟨.polynomial 12,[54,
    15,
    53,
    16,
    58],⟨areaIndex (6,8,9),true,(116003/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[52,
    13,
    50,
    14,
    11],⟨areaIndex (7,8,9),true,(2148/15625)⟩⟩,
    .regular ⟨.polynomial 14,[49,
    27,
    47,
    33,
    45],⟨areaIndex (3,4,7),true,(68967/500000)⟩⟩,
    .regular ⟨.polynomial 15,[49,
    28,
    48,
    31,
    46],⟨areaIndex (3,5,7),true,(29003/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7),true,(29003/200000)⟩,
    ⟨areaIndex (3,4,7),true,(68967/500000)⟩,
    ⟨areaIndex (7,8,9),true,(2148/15625)⟩,
    ⟨areaIndex (6,8,9),true,(116003/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75587/500000)⟩,
    ⟨areaIndex (4,5,7),true,(24513/250000)⟩,
    ⟨areaIndex (3,8,9),true,(4759/40000)⟩,
    ⟨areaIndex (1,4,9),true,(39081/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [30,
    47] ⟨areaIndex (2,6,8),true,(54833/500000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [78,
    69] ⟨areaIndex (1,2,3),true,(13929/125000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [26,
    36] ⟨areaIndex (3,4,6),true,(78249/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [46,
    37] ⟨areaIndex (2,3,4),true,(154479/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    35] ⟨areaIndex (3,5,6),true,(155419/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [45,
    36] ⟨areaIndex (2,3,5),true,(32481/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[105,
    47,
    94,
    104,
    100,
    52,
    15],⟨areaIndex (3,6,9),true,(69219/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[106,
    48,
    95,
    105,
    90,
    46,
    25],⟨areaIndex (6,7,8),true,(165337/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(165337/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(69219/500000)⟩,
    ⟨areaIndex (2,3,5),true,(32481/200000)⟩,
    ⟨areaIndex (3,5,6),true,(155419/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(154479/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(78249/500000)⟩,
    ⟨areaIndex (1,2,3),true,(13929/125000)⟩,
    ⟨areaIndex (2,6,8),true,(54833/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[101,
    1,
    92,
    104,
    111,
    6,
    85],⟨areaIndex (1,2,6),true,(128431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[102,
    2,
    93,
    105,
    109,
    20,
    64],⟨areaIndex (1,6,7),true,(135551/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[100,
    35,
    96,
    101,
    105,
    45,
    39],⟨areaIndex (3,6,8),true,(157299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[90,
    52,
    74,
    2,
    77,
    24,
    16],⟨areaIndex (4,6,7),true,(72403/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[91,
    53,
    75,
    3,
    67,
    50,
    29],⟨areaIndex (6,7,9),true,(14603/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[86,
    8,
    76,
    85,
    20,
    46,
    39],⟨areaIndex (4,6,9),true,(13701/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[78,
    35,
    67,
    21,
    92,
    27,
    53],⟨areaIndex (2,7,9),true,(24881/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[75,
    35,
    73,
    78,
    13,
    9,
    63],⟨areaIndex (2,3,6),true,(53083/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6),true,(53083/500000)⟩,
    ⟨areaIndex (2,7,9),true,(24881/250000)⟩,
    ⟨areaIndex (4,6,9),true,(13701/125000)⟩,
    ⟨areaIndex (6,7,9),true,(14603/100000)⟩,
    ⟨areaIndex (4,6,7),true,(72403/500000)⟩,
    ⟨areaIndex (3,6,8),true,(157299/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135551/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128431/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[76,
    32,
    69,
    75,
    14,
    10,
    64],⟨areaIndex (2,3,9),true,(28939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[77,
    33,
    70,
    76,
    91,
    48],⟨areaIndex (3,5,9),false,(156851/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[78,
    34,
    71,
    77,
    29,
    18,
    47],⟨areaIndex (3,7,9),true,(6873/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[53,
    40,
    25,
    52,
    116,
    111,
    106],⟨areaIndex (0,5,9),true,(101257/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[54,
    41,
    26,
    53,
    94,
    87,
    81],⟨areaIndex (1,5,9),true,(64211/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[55,
    42,
    27,
    54,
    29,
    85],⟨areaIndex (1,8,9),false,(546421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[56,
    43,
    28,
    55,
    16,
    67,
    62],⟨areaIndex (2,5,9),true,(156283/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[57,
    44,
    29,
    56,
    7,
    67,
    22],⟨areaIndex (2,6,9),true,(9833/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,9),true,(9833/100000)⟩,
    ⟨areaIndex (2,5,9),true,(156283/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546421/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64211/250000)⟩,
    ⟨areaIndex (0,5,9),true,(101257/500000)⟩,
    ⟨areaIndex (3,7,9),true,(6873/62500)⟩,
    ⟨areaIndex (3,5,9),false,(156851/500000)⟩,
    ⟨areaIndex (2,3,9),true,(28939/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[58,
    45,
    30,
    57,
    19,
    51,
    44],⟨areaIndex (5,6,9),true,(9533/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[59,
    46,
    31,
    58,
    25,
    30,
    43],⟨areaIndex (5,7,9),true,(158409/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[114,
    122,
    21],⟨areaIndex (0,3,5),true,(8207/20000)⟩⟩,
    .regular ⟨.polynomial 23,[123,
    112,
    16],⟨areaIndex (0,3,8),true,(343299/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[124,
    112,
    21],⟨areaIndex (0,3,9),true,(162219/500000)⟩⟩,
    .regular ⟨.polynomial 25,[111,
    9,
    45],⟨areaIndex (0,5,8),true,(194257/500000)⟩⟩,
    .regular ⟨.polynomial 26,[116,
    115,
    22],⟨areaIndex (0,7,8),true,(351337/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[35,
    22,
    75],⟨areaIndex (1,2,4),true,(74521/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,2,4),true,(74521/200000)⟩,
    ⟨areaIndex (0,7,8),true,(351337/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(194257/500000)⟩,
    ⟨areaIndex (0,3,9),true,(162219/500000)⟩,
    ⟨areaIndex (0,3,8),true,(343299/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(8207/20000)⟩,
    ⟨areaIndex (5,7,9),true,(158409/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(9533/62500)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 28,[23,
    89,
    8],⟨areaIndex (1,2,9),true,(319761/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[37,
    105,
    30],⟨areaIndex (1,3,4),true,(12521/31250)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    106,
    29],⟨areaIndex (1,3,5),true,(6407/15625)⟩⟩,
    .regular ⟨.polynomial 31,[107,
    92,
    28],⟨areaIndex (1,3,9),true,(162219/500000)⟩⟩,
    .regular ⟨.polynomial 32,[40,
    26,
    24],⟨areaIndex (1,4,7),true,(431531/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    94,
    24],⟨areaIndex (1,7,9),true,(374581/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[96,
    95,
    41],⟨areaIndex (1,8,9),true,(302003/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[49,
    81,
    60],⟨areaIndex (2,4,8),true,(157233/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,8),true,(157233/500000)⟩,
    ⟨areaIndex (1,8,9),true,(302003/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374581/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431531/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(162219/500000)⟩,
    ⟨areaIndex (1,3,5),true,(6407/15625)⟩,
    ⟨areaIndex (1,3,4),true,(12521/31250)⟩,
    ⟨areaIndex (1,2,9),true,(319761/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 36,[50,
    17,
    56],⟨areaIndex (2,5,8),true,(377749/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[47,
    74,
    62],⟨areaIndex (3,4,8),true,(12199/40000)⟩⟩,
    .regular ⟨.polynomial 38,[48,
    51,
    58],⟨areaIndex (3,5,8),true,(160319/500000)⟩⟩,
    .regular ⟨.polynomial 39,[64,
    29,
    46],⟨areaIndex (4,6,8),true,(318611/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[60,
    19,
    47],⟨areaIndex (5,6,8),true,(361531/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[61,
    19,
    47],⟨areaIndex (5,7,8),true,(388881/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[110,
    67,
    7],⟨areaIndex (1,4,9),false,(497437/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[107,
    63,
    8],⟨areaIndex (1,5,9),false,(150319/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,5,9),false,(150319/250000)⟩,
    ⟨areaIndex (1,4,9),false,(497437/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(388881/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361531/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(318611/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(160319/500000)⟩,
    ⟨areaIndex (3,4,8),true,(12199/40000)⟩,
    ⟨areaIndex (2,5,8),true,(377749/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 42,[19,
    74,
    28,
    81,
    30],⟨areaIndex (0,4,9),true,(7811/50000)⟩⟩,
    .regular ⟨.polynomial 2,[127,
    50,
    12,
    98,
    120],⟨areaIndex (2,4,7),true,(28073/250000)⟩⟩,
    .regular ⟨.polynomial 3,[48,
    115,
    18,
    58,
    125],⟨areaIndex (1,2,8),true,(149761/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[129,
    32,
    13,
    100,
    88],⟨areaIndex (1,3,7),true,(105899/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    68,
    13,
    11,
    112],⟨areaIndex (2,8,9),true,(128487/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    79,
    32,
    86,
    6],⟨areaIndex (3,5,9),true,(4347/40000)⟩⟩,
    .regular ⟨.polynomial 8,[20,
    75,
    119,
    87,
    88],⟨areaIndex (1,4,9),true,(97703/500000)⟩⟩,
    .regular ⟨.polynomial 9,[63,
    76,
    16,
    13,
    119],⟨areaIndex (3,8,9),true,(11899/100000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,8,9),true,(11899/100000)⟩,
    ⟨areaIndex (1,4,9),true,(97703/500000)⟩,
    ⟨areaIndex (3,5,9),true,(4347/40000)⟩,
    ⟨areaIndex (2,8,9),true,(128487/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105899/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149761/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(28073/250000)⟩,
    ⟨areaIndex (0,4,9),true,(7811/50000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 10,[123,
    78,
    19,
    82,
    9],⟨areaIndex (4,5,7),true,(19613/200000)⟩⟩,
    .regular ⟨.polynomial 11,[122,
    114,
    2,
    115,
    35],⟨areaIndex (1,4,6),true,(151179/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[119,
    115,
    37,
    116,
    36],⟨areaIndex (1,5,6),true,(40409/250000)⟩⟩,
    .regular ⟨.polynomial 12,[117,
    34,
    116,
    14,
    121],⟨areaIndex (6,8,9),true,(58007/500000)⟩⟩,
    .regular ⟨.polynomial 13,[22,
    76,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(11/80)⟩⟩,
    .regular ⟨.polynomial 14,[57,
    90,
    110,
    19,
    108],⟨areaIndex (3,4,7),true,(8621/62500)⟩⟩,
    .regular ⟨.polynomial 15,[56,
    91,
    111,
    19,
    109],⟨areaIndex (3,5,7),true,(72509/500000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    131] ⟨areaIndex (1,2,3),true,(55717/500000)⟩]
def state9 : List Endpoint := [⟨areaIndex (1,2,3),true,(55717/500000)⟩,
    ⟨areaIndex (3,5,7),true,(72509/500000)⟩,
    ⟨areaIndex (3,4,7),true,(8621/62500)⟩,
    ⟨areaIndex (7,8,9),true,(11/80)⟩,
    ⟨areaIndex (6,8,9),true,(58007/500000)⟩,
    ⟨areaIndex (1,5,6),true,(40409/250000)⟩,
    ⟨areaIndex (1,4,6),true,(151179/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(19613/200000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [26,
    42] ⟨areaIndex (1,7,8),true,(174503/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [21,
    99] ⟨areaIndex (3,4,6),true,(3913/25000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    100] ⟨areaIndex (2,3,4),true,(38621/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [22,
    98] ⟨areaIndex (3,5,6),true,(77719/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [27,
    99] ⟨areaIndex (2,3,5),true,(162411/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[168,
    110,
    157,
    167,
    40,
    52,
    15],⟨areaIndex (3,6,9),true,(8653/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[169,
    111,
    158,
    168,
    39,
    109,
    24],⟨areaIndex (6,7,8),true,(165343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[164,
    1,
    155,
    167,
    174,
    7,
    38],⟨areaIndex (1,2,6),true,(8027/62500)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,6),true,(8027/62500)⟩,
    ⟨areaIndex (6,7,8),true,(165343/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(8653/62500)⟩,
    ⟨areaIndex (2,3,5),true,(162411/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(77719/500000)⟩,
    ⟨areaIndex (2,3,4),true,(38621/250000)⟩,
    ⟨areaIndex (3,4,6),true,(3913/25000)⟩,
    ⟨areaIndex (1,7,8),true,(174503/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[165,
    2,
    156,
    168,
    172,
    20,
    34],⟨areaIndex (1,6,7),true,(67777/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[163,
    61,
    159,
    164,
    45,
    31,
    102],⟨areaIndex (3,6,8),true,(31461/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[153,
    115,
    15,
    2,
    37,
    24,
    17],⟨areaIndex (4,6,7),true,(7241/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[154,
    116,
    16,
    3,
    37,
    60,
    49],⟨areaIndex (6,7,9),true,(73021/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[149,
    8,
    17,
    148,
    21,
    109,
    102],⟨areaIndex (4,6,9),true,(10961/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[141,
    98,
    38,
    22,
    155,
    27,
    116],⟨areaIndex (2,7,9),true,(12441/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[138,
    94,
    39,
    57,
    14,
    9,
    126],⟨areaIndex (2,3,9),true,(115761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[139,
    95,
    40,
    58,
    44,
    110],⟨areaIndex (3,5,9),false,(313677/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,5,9),false,(313677/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115761/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12441/125000)⟩,
    ⟨areaIndex (4,6,9),true,(10961/100000)⟩,
    ⟨areaIndex (6,7,9),true,(73021/500000)⟩,
    ⟨areaIndex (4,6,7),true,(7241/50000)⟩,
    ⟨areaIndex (3,6,8),true,(31461/200000)⟩,
    ⟨areaIndex (1,6,7),true,(67777/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[140,
    96,
    41,
    59,
    28,
    17,
    109],⟨areaIndex (3,7,9),true,(27493/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[135,
    5,
    138,
    8,
    148,
    24,
    107],⟨areaIndex (4,5,6),true,(93621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[60,
    22,
    139,
    140,
    184,
    171,
    33],⟨areaIndex (0,4,6),true,(73087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[61,
    23,
    140,
    141,
    184,
    53,
    63],⟨areaIndex (0,5,6),true,(32387/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[118,
    105,
    28,
    117,
    57,
    176,
    54],⟨areaIndex (0,5,9),true,(40503/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[119,
    106,
    29,
    118,
    16,
    130,
    44],⟨areaIndex (2,5,9),true,(78143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[120,
    107,
    30,
    119,
    18,
    4,
    41],⟨areaIndex (5,6,9),true,(152541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[121,
    108,
    31,
    120,
    24,
    30,
    41],⟨areaIndex (5,7,9),true,(79211/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,9),true,(79211/500000)⟩,
    ⟨areaIndex (5,6,9),true,(152541/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(78143/500000)⟩,
    ⟨areaIndex (0,5,9),true,(40503/200000)⟩,
    ⟨areaIndex (0,5,6),true,(32387/200000)⟩,
    ⟨areaIndex (0,4,6),true,(73087/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93621/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(27493/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 22,[4,
    184,
    20],⟨areaIndex (0,3,5),true,(410373/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[185,
    174,
    15],⟨areaIndex (0,3,8),true,(68661/200000)⟩⟩,
    .regular ⟨.polynomial 24,[186,
    174,
    20],⟨areaIndex (0,3,9),true,(10139/31250)⟩⟩,
    .regular ⟨.polynomial 45,[173,
    42,
    112],⟨areaIndex (0,4,8),true,(17111/50000)⟩⟩,
    .regular ⟨.polynomial 25,[174,
    7,
    108],⟨areaIndex (0,5,8),true,(77703/200000)⟩⟩,
    .regular ⟨.polynomial 26,[179,
    178,
    22],⟨areaIndex (0,7,8),true,(351343/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[36,
    22,
    138],⟨areaIndex (1,2,4),true,(372611/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[37,
    167,
    29],⟨areaIndex (1,3,4),true,(400699/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,4),true,(400699/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372611/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351343/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(77703/200000)⟩,
    ⟨areaIndex (0,4,8),true,(17111/50000)⟩,
    ⟨areaIndex (0,3,9),true,(10139/31250)⟩,
    ⟨areaIndex (0,3,8),true,(68661/200000)⟩,
    ⟨areaIndex (0,3,5),true,(410373/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 30,[37,
    168,
    28],⟨areaIndex (1,3,5),true,(205037/500000)⟩⟩,
    .regular ⟨.polynomial 31,[169,
    154,
    27],⟨areaIndex (1,3,9),true,(10139/31250)⟩⟩,
    .regular ⟨.polynomial 32,[40,
    25,
    23],⟨areaIndex (1,4,7),true,(431553/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    156,
    23],⟨areaIndex (1,7,9),true,(93649/250000)⟩⟩,
    .regular ⟨.polynomial 34,[158,
    157,
    40],⟨areaIndex (1,8,9),true,(151007/500000)⟩⟩,
    .regular ⟨.polynomial 35,[48,
    143,
    122],⟨areaIndex (2,4,8),true,(314487/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[49,
    16,
    118],⟨areaIndex (2,5,8),true,(377773/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[47,
    136,
    124],⟨areaIndex (3,4,8),true,(30499/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,8),true,(30499/100000)⟩,
    ⟨areaIndex (2,5,8),true,(377773/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314487/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(151007/500000)⟩,
    ⟨areaIndex (1,7,9),true,(93649/250000)⟩,
    ⟨areaIndex (1,4,7),true,(431553/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(10139/31250)⟩,
    ⟨areaIndex (1,3,5),true,(205037/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 38,[48,
    50,
    120],⟨areaIndex (3,5,8),true,(64133/200000)⟩⟩,
    .regular ⟨.polynomial 39,[126,
    28,
    45],⟨areaIndex (4,6,8),true,(9957/31250)⟩⟩,
    .regular ⟨.polynomial 40,[122,
    19,
    46],⟨areaIndex (5,6,8),true,(72311/200000)⟩⟩,
    .regular ⟨.polynomial 41,[123,
    19,
    46],⟨areaIndex (5,7,8),true,(194461/500000)⟩⟩,
    .regular ⟨.polynomial 0,[172,
    129,
    7],⟨areaIndex (1,4,9),false,(248713/500000)⟩⟩,
    .regular ⟨.polynomial 1,[169,
    125,
    8],⟨areaIndex (1,5,9),false,(120253/200000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    136,
    25,
    143,
    30],⟨areaIndex (0,4,9),true,(31247/200000)⟩⟩,
    .regular ⟨.polynomial 2,[189,
    49,
    12,
    160,
    182],⟨areaIndex (2,4,7),true,(112297/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,7),true,(112297/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(31247/200000)⟩,
    ⟨areaIndex (1,5,9),false,(120253/200000)⟩,
    ⟨areaIndex (1,4,9),false,(248713/500000)⟩,
    ⟨areaIndex (5,7,8),true,(194461/500000)⟩,
    ⟨areaIndex (5,6,8),true,(72311/200000)⟩,
    ⟨areaIndex (4,6,8),true,(9957/31250)⟩,
    ⟨areaIndex (3,5,8),true,(64133/200000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 3,[48,
    177,
    17,
    120,
    187],⟨areaIndex (1,2,8),true,(149763/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[191,
    32,
    13,
    162,
    150],⟨areaIndex (1,3,7),true,(105903/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    130,
    13,
    11,
    174],⟨areaIndex (2,8,9),true,(64249/500000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    141,
    94,
    148,
    6],⟨areaIndex (3,5,9),true,(108679/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[181,
    145,
    51,
    12,
    139],⟨areaIndex (1,3,8),true,(75751/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    138,
    182,
    150,
    151],⟨areaIndex (1,4,9),true,(195411/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    139,
    17,
    14,
    182],⟨areaIndex (3,8,9),true,(119/1000)⟩⟩,
    .regular ⟨.polynomial 10,[186,
    141,
    20,
    145,
    10],⟨areaIndex (4,5,7),true,(98071/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,7),true,(98071/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(119/1000)⟩,
    ⟨areaIndex (1,4,9),true,(195411/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(75751/500000)⟩,
    ⟨areaIndex (3,5,9),true,(108679/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(64249/500000)⟩,
    ⟨areaIndex (1,3,7),true,(105903/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149763/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 11,[185,
    177,
    2,
    178,
    98],⟨areaIndex (1,4,6),true,(7559/50000)⟩⟩,
    .regular ⟨.polynomial 12,[179,
    34,
    178,
    14,
    183],⟨areaIndex (6,8,9),true,(58011/500000)⟩⟩,
    .regular ⟨.polynomial 13,[22,
    138,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(27503/200000)⟩⟩,
    .regular ⟨.polynomial 14,[56,
    152,
    172,
    19,
    170],⟨areaIndex (3,4,7),true,(68971/500000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    153,
    173,
    19,
    171],⟨areaIndex (3,5,7),true,(145027/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [51,
    172] ⟨areaIndex (2,6,8),true,(109671/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [26,
    104] ⟨areaIndex (1,7,8),true,(17451/100000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [21,
    161] ⟨areaIndex (3,4,6),true,(156527/1000000)⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,6),true,(156527/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(17451/100000)⟩,
    ⟨areaIndex (2,6,8),true,(109671/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(145027/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68971/500000)⟩,
    ⟨areaIndex (7,8,9),true,(27503/200000)⟩,
    ⟨areaIndex (6,8,9),true,(58011/500000)⟩,
    ⟨areaIndex (1,4,6),true,(7559/50000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    162] ⟨areaIndex (2,3,4),true,(77247/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [22,
    160] ⟨areaIndex (3,5,6),true,(19431/125000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [27,
    161] ⟨areaIndex (2,3,5),true,(162421/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[230,
    172,
    47,
    229,
    40,
    52,
    15],⟨areaIndex (3,6,9),true,(138453/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[231,
    173,
    48,
    230,
    38,
    171,
    24],⟨areaIndex (6,7,8),true,(165349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[226,
    1,
    217,
    229,
    233,
    19,
    33],⟨areaIndex (1,6,7),true,(135557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[224,
    59,
    220,
    51,
    44,
    30,
    163],⟨areaIndex (3,6,8),true,(2458/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[214,
    176,
    76,
    63,
    36,
    23,
    15],⟨areaIndex (4,6,7),true,(36207/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,6,7),true,(36207/250000)⟩,
    ⟨areaIndex (3,6,8),true,(2458/15625)⟩,
    ⟨areaIndex (1,6,7),true,(135557/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165349/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138453/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162421/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(19431/125000)⟩,
    ⟨areaIndex (2,3,4),true,(77247/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[215,
    177,
    77,
    64,
    36,
    58,
    48],⟨areaIndex (6,7,9),true,(146049/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[210,
    7,
    78,
    209,
    19,
    170,
    163],⟨areaIndex (4,6,9),true,(27403/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[202,
    159,
    37,
    20,
    216,
    26,
    177],⟨areaIndex (2,7,9),true,(9953/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[199,
    32,
    197,
    80,
    75,
    8,
    187],⟨areaIndex (2,3,6),true,(10617/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[200,
    156,
    39,
    119,
    76,
    9,
    188],⟨areaIndex (2,3,9),true,(23153/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[201,
    157,
    40,
    120,
    44,
    172],⟨areaIndex (3,5,9),false,(78417/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[202,
    158,
    41,
    121,
    28,
    17,
    171],⟨areaIndex (3,7,9),true,(13747/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[197,
    6,
    200,
    9,
    210,
    23,
    169],⟨areaIndex (4,5,6),true,(46811/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,5,6),true,(46811/500000)⟩,
    ⟨areaIndex (3,7,9),true,(13747/125000)⟩,
    ⟨areaIndex (3,5,9),false,(78417/250000)⟩,
    ⟨areaIndex (2,3,9),true,(23153/200000)⟩,
    ⟨areaIndex (2,3,6),true,(10617/100000)⟩,
    ⟨areaIndex (2,7,9),true,(9953/100000)⟩,
    ⟨areaIndex (4,6,9),true,(27403/250000)⟩,
    ⟨areaIndex (6,7,9),true,(146049/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[122,
    22,
    201,
    202,
    246,
    52,
    33],⟨areaIndex (0,4,6),true,(146179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[179,
    166,
    26,
    178,
    56,
    237,
    52],⟨areaIndex (0,5,9),true,(202519/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[180,
    167,
    27,
    179,
    49,
    213,
    207],⟨areaIndex (1,5,9),true,(256849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[181,
    168,
    28,
    180,
    30,
    211],⟨areaIndex (1,8,9),false,(546419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[182,
    169,
    29,
    181,
    17,
    193,
    45],⟨areaIndex (2,5,9),true,(39073/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[183,
    170,
    30,
    182,
    9,
    193,
    23],⟨areaIndex (2,6,9),true,(24583/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[184,
    171,
    31,
    183,
    20,
    6,
    43],⟨areaIndex (5,6,9),true,(38137/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[185,
    172,
    32,
    184,
    26,
    31,
    43],⟨areaIndex (5,7,9),true,(31687/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,7,9),true,(31687/200000)⟩,
    ⟨areaIndex (5,6,9),true,(38137/250000)⟩,
    ⟨areaIndex (2,6,9),true,(24583/250000)⟩,
    ⟨areaIndex (2,5,9),true,(39073/250000)⟩,
    ⟨areaIndex (1,8,9),false,(546419/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(256849/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(202519/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146179/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 22,[68,
    248,
    22],⟨areaIndex (0,3,5),true,(410383/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[249,
    238,
    18],⟨areaIndex (0,3,8),true,(21457/62500)⟩⟩,
    .regular ⟨.polynomial 24,[250,
    238,
    22],⟨areaIndex (0,3,9),true,(324453/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[237,
    44,
    176],⟨areaIndex (0,4,8),true,(68447/200000)⟩⟩,
    .regular ⟨.polynomial 25,[238,
    10,
    172],⟨areaIndex (0,5,8),true,(388519/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[243,
    242,
    24],⟨areaIndex (0,7,8),true,(351349/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[37,
    86,
    202],⟨areaIndex (1,2,4),true,(93153/250000)⟩⟩,
    .regular ⟨.polynomial 28,[87,
    216,
    9],⟨areaIndex (1,2,9),true,(79941/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,2,9),true,(79941/250000)⟩,
    ⟨areaIndex (1,2,4),true,(93153/250000)⟩,
    ⟨areaIndex (0,7,8),true,(351349/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388519/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68447/200000)⟩,
    ⟨areaIndex (0,3,9),true,(324453/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(21457/62500)⟩,
    ⟨areaIndex (0,3,5),true,(410383/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 29,[39,
    232,
    32],⟨areaIndex (1,3,4),true,(400707/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[102,
    233,
    31],⟨areaIndex (1,3,5),true,(102521/250000)⟩⟩,
    .regular ⟨.polynomial 31,[234,
    219,
    30],⟨areaIndex (1,3,9),true,(324453/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[42,
    29,
    27],⟨areaIndex (1,4,7),true,(86313/200000)⟩⟩,
    .regular ⟨.polynomial 33,[30,
    221,
    27],⟨areaIndex (1,7,9),true,(187303/500000)⟩⟩,
    .regular ⟨.polynomial 34,[223,
    222,
    43],⟨areaIndex (1,8,9),true,(151011/500000)⟩⟩,
    .regular ⟨.polynomial 35,[51,
    208,
    187],⟨areaIndex (2,4,8),true,(157249/500000)⟩⟩,
    .regular ⟨.polynomial 36,[52,
    18,
    183],⟨areaIndex (2,5,8),true,(37779/100000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,8),true,(37779/100000)⟩,
    ⟨areaIndex (2,4,8),true,(157249/500000)⟩,
    ⟨areaIndex (1,8,9),true,(151011/500000)⟩,
    ⟨areaIndex (1,7,9),true,(187303/500000)⟩,
    ⟨areaIndex (1,4,7),true,(86313/200000)⟩,
    ⟨areaIndex (1,3,9),true,(324453/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(102521/250000)⟩,
    ⟨areaIndex (1,3,4),true,(400707/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 37,[49,
    201,
    189],⟨areaIndex (3,4,8),true,(61/200)⟩⟩,
    .regular ⟨.polynomial 38,[50,
    53,
    185],⟨areaIndex (3,5,8),true,(320679/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[191,
    32,
    48],⟨areaIndex (4,6,8),true,(159317/500000)⟩⟩,
    .regular ⟨.polynomial 40,[187,
    20,
    49],⟨areaIndex (5,6,8),true,(36157/100000)⟩⟩,
    .regular ⟨.polynomial 41,[188,
    20,
    49],⟨areaIndex (5,7,8),true,(7779/20000)⟩⟩,
    .regular ⟨.polynomial 0,[237,
    194,
    7],⟨areaIndex (1,4,9),false,(248709/500000)⟩⟩,
    .regular ⟨.polynomial 1,[234,
    190,
    8],⟨areaIndex (1,5,9),false,(601257/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    201,
    29,
    208,
    33],⟨areaIndex (0,4,9),true,(78121/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,9),true,(78121/500000)⟩,
    ⟨areaIndex (1,5,9),false,(601257/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(248709/500000)⟩,
    ⟨areaIndex (5,7,8),true,(7779/20000)⟩,
    ⟨areaIndex (5,6,8),true,(36157/100000)⟩,
    ⟨areaIndex (4,6,8),true,(159317/500000)⟩,
    ⟨areaIndex (3,5,8),true,(320679/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(61/200)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 2,[254,
    52,
    12,
    225,
    247],⟨areaIndex (2,4,7),true,(112301/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[113,
    242,
    18,
    60,
    252],⟨areaIndex (1,2,8),true,(149767/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[256,
    35,
    13,
    227,
    215],⟨areaIndex (1,3,7),true,(52953/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    195,
    13,
    11,
    239],⟨areaIndex (2,8,9),true,(128507/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    206,
    33,
    213,
    6],⟨areaIndex (3,5,9),true,(108683/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[246,
    210,
    54,
    12,
    204],⟨areaIndex (1,3,8),true,(151507/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    203,
    247,
    215,
    216],⟨areaIndex (1,4,9),true,(48853/250000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    204,
    17,
    14,
    247],⟨areaIndex (3,8,9),true,(119007/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,8,9),true,(119007/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(48853/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151507/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108683/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128507/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52953/500000)⟩,
    ⟨areaIndex (1,2,8),true,(149767/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112301/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 10,[251,
    206,
    20,
    210,
    10],⟨areaIndex (4,5,7),true,(3923/40000)⟩⟩,
    .regular ⟨.polynomial 11,[250,
    242,
    2,
    243,
    37],⟨areaIndex (1,4,6),true,(151181/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[247,
    243,
    39,
    244,
    38],⟨areaIndex (1,5,6),true,(161637/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[245,
    36,
    244,
    15,
    249],⟨areaIndex (6,8,9),true,(116027/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    204,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(137527/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[60,
    218,
    238,
    20,
    236],⟨areaIndex (3,4,7),true,(34487/250000)⟩⟩,
    .regular ⟨.polynomial 15,[59,
    219,
    239,
    20,
    237],⟨areaIndex (3,5,7),true,(29007/200000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    238] ⟨areaIndex (2,6,8),true,(27419/250000)⟩]
def state25 : List Endpoint := [⟨areaIndex (2,6,8),true,(27419/250000)⟩,
    ⟨areaIndex (3,5,7),true,(29007/200000)⟩,
    ⟨areaIndex (3,4,7),true,(34487/250000)⟩,
    ⟨areaIndex (7,8,9),true,(137527/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(116027/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161637/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(151181/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(3923/40000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    260] ⟨areaIndex (1,2,3),true,(22287/200000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(43629/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    228] ⟨areaIndex (3,4,6),true,(39133/250000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    229] ⟨areaIndex (2,3,4),true,(309/2000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    227] ⟨areaIndex (3,5,6),true,(31091/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    228] ⟨areaIndex (2,3,5),true,(162429/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[297,
    239,
    114,
    296,
    43,
    57,
    17],⟨areaIndex (3,6,9),true,(138457/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[298,
    240,
    115,
    297,
    41,
    238,
    26],⟨areaIndex (6,7,8),true,(165353/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,7,8),true,(165353/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138457/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162429/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(31091/200000)⟩,
    ⟨areaIndex (2,3,4),true,(309/2000)⟩,
    ⟨areaIndex (3,4,6),true,(39133/250000)⟩,
    ⟨areaIndex (1,7,8),true,(43629/250000)⟩,
    ⟨areaIndex (1,2,3),true,(22287/200000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[293,
    1,
    284,
    296,
    300,
    21,
    35],⟨areaIndex (1,6,7),true,(135559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[291,
    65,
    287,
    56,
    47,
    32,
    230],⟨areaIndex (3,6,8),true,(39329/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[281,
    243,
    15,
    130,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(144833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[282,
    244,
    16,
    131,
    38,
    64,
    51],⟨areaIndex (6,7,9),true,(73027/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[277,
    7,
    17,
    276,
    21,
    237,
    230],⟨areaIndex (4,6,9),true,(109613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[269,
    226,
    39,
    22,
    283,
    28,
    244],⟨areaIndex (2,7,9),true,(99531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[266,
    34,
    264,
    19,
    13,
    8,
    254],⟨areaIndex (2,3,6),true,(106171/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[267,
    223,
    41,
    60,
    14,
    9,
    255],⟨areaIndex (2,3,9),true,(14471/125000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,9),true,(14471/125000)⟩,
    ⟨areaIndex (2,3,6),true,(106171/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99531/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109613/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(73027/500000)⟩,
    ⟨areaIndex (4,6,7),true,(144833/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(39329/250000)⟩,
    ⟨areaIndex (1,6,7),true,(135559/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[268,
    224,
    42,
    61,
    46,
    239],⟨areaIndex (3,5,9),false,(156831/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[269,
    225,
    43,
    62,
    30,
    18,
    238],⟨areaIndex (3,7,9),true,(109979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[62,
    22,
    267,
    268,
    312,
    54,
    34],⟨areaIndex (0,4,6),true,(146183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[63,
    23,
    268,
    269,
    312,
    54,
    65],⟨areaIndex (0,5,6),true,(161937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[246,
    233,
    28,
    245,
    59,
    304,
    55],⟨areaIndex (0,5,9),true,(101261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[247,
    234,
    29,
    246,
    51,
    280,
    274],⟨areaIndex (1,5,9),true,(256851/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[248,
    235,
    30,
    247,
    32,
    278],⟨areaIndex (1,8,9),false,(273209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[249,
    236,
    31,
    248,
    17,
    260,
    47],⟨areaIndex (2,5,9),true,(156297/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,9),true,(156297/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(273209/500000)⟩,
    ⟨areaIndex (1,5,9),true,(256851/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(101261/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161937/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146183/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109979/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(156831/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[250,
    237,
    32,
    249,
    9,
    260,
    24],⟨areaIndex (2,6,9),true,(98333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[251,
    238,
    33,
    250,
    20,
    73,
    45],⟨areaIndex (5,6,9),true,(19069/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[252,
    239,
    34,
    251,
    27,
    33,
    45],⟨areaIndex (5,7,9),true,(39611/250000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    315,
    22],⟨areaIndex (0,3,5),true,(51299/125000)⟩⟩,
    .regular ⟨.polynomial 23,[316,
    305,
    18],⟨areaIndex (0,3,8),true,(85829/250000)⟩⟩,
    .regular ⟨.polynomial 24,[317,
    305,
    22],⟨areaIndex (0,3,9),true,(324457/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[304,
    46,
    243],⟨areaIndex (0,4,8),true,(171121/500000)⟩⟩,
    .regular ⟨.polynomial 25,[305,
    10,
    239],⟨areaIndex (0,5,8),true,(194261/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,8),true,(194261/500000)⟩,
    ⟨areaIndex (0,4,8),true,(171121/500000)⟩,
    ⟨areaIndex (0,3,9),true,(324457/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(85829/250000)⟩,
    ⟨areaIndex (0,3,5),true,(51299/125000)⟩,
    ⟨areaIndex (5,7,9),true,(39611/250000)⟩,
    ⟨areaIndex (5,6,9),true,(19069/125000)⟩,
    ⟨areaIndex (2,6,9),true,(98333/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 26,[310,
    309,
    24],⟨areaIndex (0,7,8),true,(351353/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[39,
    153,
    269],⟨areaIndex (1,2,4),true,(372613/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[154,
    283,
    9],⟨areaIndex (1,2,9),true,(63953/200000)⟩⟩,
    .regular ⟨.polynomial 29,[41,
    299,
    32],⟨areaIndex (1,3,4),true,(400713/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[41,
    300,
    31],⟨areaIndex (1,3,5),true,(102523/250000)⟩⟩,
    .regular ⟨.polynomial 31,[301,
    286,
    30],⟨areaIndex (1,3,9),true,(324457/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[44,
    29,
    27],⟨areaIndex (1,4,7),true,(431573/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[30,
    288,
    27],⟨areaIndex (1,7,9),true,(374613/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,7,9),true,(374613/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431573/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324457/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(102523/250000)⟩,
    ⟨areaIndex (1,3,4),true,(400713/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(63953/200000)⟩,
    ⟨areaIndex (1,2,4),true,(372613/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351353/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 34,[290,
    289,
    44],⟨areaIndex (1,8,9),true,(302027/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    275,
    254],⟨areaIndex (2,4,8),true,(314507/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    18,
    250],⟨areaIndex (2,5,8),true,(94451/250000)⟩⟩,
    .regular ⟨.polynomial 37,[51,
    268,
    256],⟨areaIndex (3,4,8),true,(305007/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[52,
    55,
    252],⟨areaIndex (3,5,8),true,(32069/100000)⟩⟩,
    .regular ⟨.polynomial 39,[258,
    32,
    49],⟨areaIndex (4,6,8),true,(3983/12500)⟩⟩,
    .regular ⟨.polynomial 40,[254,
    20,
    50],⟨areaIndex (5,6,8),true,(361579/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[255,
    20,
    50],⟨areaIndex (5,7,8),true,(388971/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (5,7,8),true,(388971/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361579/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(3983/12500)⟩,
    ⟨areaIndex (3,5,8),true,(32069/100000)⟩,
    ⟨areaIndex (3,4,8),true,(305007/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(94451/250000)⟩,
    ⟨areaIndex (2,4,8),true,(314507/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302027/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 0,[304,
    261,
    7],⟨areaIndex (1,4,9),false,(497413/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[301,
    257,
    8],⟨areaIndex (1,5,9),false,(150313/250000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    268,
    29,
    275,
    33],⟨areaIndex (0,4,9),true,(156247/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[321,
    53,
    12,
    292,
    314],⟨areaIndex (2,4,7),true,(112303/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[51,
    309,
    18,
    62,
    319],⟨areaIndex (1,2,8),true,(14977/100000)⟩⟩,
    .regular ⟨.polynomial 4,[323,
    35,
    13,
    294,
    282],⟨areaIndex (1,3,7),true,(26477/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    262,
    13,
    11,
    306],⟨areaIndex (2,8,9),true,(128513/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    273,
    33,
    280,
    6],⟨areaIndex (3,5,9),true,(21737/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,9),true,(21737/200000)⟩,
    ⟨areaIndex (2,8,9),true,(128513/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(26477/250000)⟩,
    ⟨areaIndex (1,2,8),true,(14977/100000)⟩,
    ⟨areaIndex (2,4,7),true,(112303/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156247/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(150313/250000)⟩,
    ⟨areaIndex (1,4,9),false,(497413/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 7,[313,
    277,
    54,
    12,
    271],⟨areaIndex (1,3,8),true,(151511/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    270,
    314,
    282,
    283],⟨areaIndex (1,4,9),true,(195413/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    271,
    17,
    14,
    314],⟨areaIndex (3,8,9),true,(119011/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[318,
    273,
    20,
    277,
    10],⟨areaIndex (4,5,7),true,(49039/500000)⟩⟩,
    .regular ⟨.polynomial 43,[313,
    309,
    38,
    310,
    37],⟨areaIndex (1,5,6),true,(80819/500000)⟩⟩,
    .regular ⟨.polynomial 12,[311,
    35,
    310,
    14,
    315],⟨areaIndex (6,8,9),true,(11603/100000)⟩⟩,
    .regular ⟨.polynomial 13,[22,
    270,
    21,
    35,
    12],⟨areaIndex (7,8,9),true,(27507/200000)⟩⟩,
    .regular ⟨.polynomial 14,[59,
    284,
    304,
    19,
    302],⟨areaIndex (3,4,7),true,(4311/31250)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,7),true,(4311/31250)⟩,
    ⟨areaIndex (7,8,9),true,(27507/200000)⟩,
    ⟨areaIndex (6,8,9),true,(11603/100000)⟩,
    ⟨areaIndex (1,5,6),true,(80819/500000)⟩,
    ⟨areaIndex (4,5,7),true,(49039/500000)⟩,
    ⟨areaIndex (3,8,9),true,(119011/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195413/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151511/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 15,[58,
    285,
    305,
    19,
    303],⟨areaIndex (3,5,7),true,(1813/12500)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    304] ⟨areaIndex (2,6,8),true,(109679/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [26,
    43] ⟨areaIndex (1,7,8),true,(174519/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [21,
    293] ⟨areaIndex (3,4,6),true,(31307/200000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    294] ⟨areaIndex (2,3,4),true,(19313/125000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [22,
    292] ⟨areaIndex (3,5,6),true,(155459/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [27,
    293] ⟨areaIndex (2,3,5),true,(32487/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[362,
    304,
    51,
    361,
    41,
    55,
    15],⟨areaIndex (3,6,9),true,(138459/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,6,9),true,(138459/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(32487/200000)⟩,
    ⟨areaIndex (3,5,6),true,(155459/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(19313/125000)⟩,
    ⟨areaIndex (3,4,6),true,(31307/200000)⟩,
    ⟨areaIndex (1,7,8),true,(174519/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(109679/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(1813/12500)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[363,
    305,
    52,
    362,
    39,
    303,
    24],⟨areaIndex (6,7,8),true,(41339/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[358,
    1,
    349,
    361,
    368,
    72,
    38],⟨areaIndex (1,2,6),true,(128433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[359,
    2,
    350,
    362,
    366,
    20,
    34],⟨areaIndex (1,6,7),true,(3389/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[357,
    64,
    353,
    56,
    46,
    31,
    296],⟨areaIndex (3,6,8),true,(157319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[347,
    309,
    15,
    2,
    37,
    24,
    16],⟨areaIndex (4,6,7),true,(36209/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[348,
    310,
    16,
    3,
    37,
    63,
    50],⟨areaIndex (6,7,9),true,(146057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[343,
    8,
    17,
    342,
    20,
    303,
    296],⟨areaIndex (4,6,9),true,(54807/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[335,
    292,
    38,
    21,
    349,
    27,
    310],⟨areaIndex (2,7,9),true,(24883/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,7,9),true,(24883/250000)⟩,
    ⟨areaIndex (4,6,9),true,(54807/500000)⟩,
    ⟨areaIndex (6,7,9),true,(146057/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36209/250000)⟩,
    ⟨areaIndex (3,6,8),true,(157319/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(3389/25000)⟩,
    ⟨areaIndex (1,2,6),true,(128433/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(41339/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[332,
    33,
    330,
    19,
    79,
    9,
    320],⟨areaIndex (2,3,6),true,(26543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[333,
    289,
    40,
    59,
    80,
    10,
    321],⟨areaIndex (2,3,9),true,(11577/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[334,
    290,
    41,
    60,
    45,
    305],⟨areaIndex (3,5,9),false,(313659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[335,
    291,
    42,
    61,
    29,
    18,
    304],⟨areaIndex (3,7,9),true,(109981/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[61,
    22,
    333,
    334,
    378,
    53,
    33],⟨areaIndex (0,4,6),true,(29237/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[62,
    23,
    334,
    335,
    378,
    53,
    64],⟨areaIndex (0,5,6),true,(80969/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[312,
    299,
    27,
    311,
    58,
    370,
    54],⟨areaIndex (0,5,9),true,(50631/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[313,
    300,
    28,
    312,
    50,
    346,
    340],⟨areaIndex (1,5,9),true,(64213/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,5,9),true,(64213/250000)⟩,
    ⟨areaIndex (0,5,9),true,(50631/250000)⟩,
    ⟨areaIndex (0,5,6),true,(80969/500000)⟩,
    ⟨areaIndex (0,4,6),true,(29237/200000)⟩,
    ⟨areaIndex (3,7,9),true,(109981/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(313659/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(11577/100000)⟩,
    ⟨areaIndex (2,3,6),true,(26543/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[314,
    301,
    29,
    313,
    17,
    325,
    45],⟨areaIndex (2,5,9),true,(1563/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[315,
    302,
    30,
    314,
    8,
    325,
    23],⟨areaIndex (2,6,9),true,(49167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[316,
    303,
    31,
    315,
    20,
    138,
    43],⟨areaIndex (5,6,9),true,(76277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[317,
    304,
    32,
    316,
    26,
    31,
    43],⟨areaIndex (5,7,9),true,(3169/20000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    380,
    22],⟨areaIndex (0,3,5),true,(410397/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[381,
    370,
    17],⟨areaIndex (0,3,8),true,(343319/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[382,
    370,
    22],⟨areaIndex (0,3,9),true,(324459/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[369,
    44,
    308],⟨areaIndex (0,4,8),true,(342247/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,8),true,(342247/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324459/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343319/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(410397/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(3169/20000)⟩,
    ⟨areaIndex (5,6,9),true,(76277/500000)⟩,
    ⟨areaIndex (2,6,9),true,(49167/500000)⟩,
    ⟨areaIndex (2,5,9),true,(1563/10000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 25,[370,
    9,
    304],⟨areaIndex (0,5,8),true,(97131/250000)⟩⟩,
    .regular ⟨.polynomial 26,[375,
    374,
    24],⟨areaIndex (0,7,8),true,(87839/250000)⟩⟩,
    .regular ⟨.polynomial 27,[104,
    24,
    334],⟨areaIndex (1,2,4),true,(186307/500000)⟩⟩,
    .regular ⟨.polynomial 28,[25,
    348,
    9],⟨areaIndex (1,2,9),true,(319767/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[106,
    364,
    32],⟨areaIndex (1,3,4),true,(100179/250000)⟩⟩,
    .regular ⟨.polynomial 30,[40,
    365,
    31],⟨areaIndex (1,3,5),true,(410097/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[366,
    351,
    30],⟨areaIndex (1,3,9),true,(324459/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[109,
    28,
    26],⟨areaIndex (1,4,7),true,(431577/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,4,7),true,(431577/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324459/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(410097/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(100179/250000)⟩,
    ⟨areaIndex (1,2,9),true,(319767/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(186307/500000)⟩,
    ⟨areaIndex (0,7,8),true,(87839/250000)⟩,
    ⟨areaIndex (0,5,8),true,(97131/250000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 33,[29,
    353,
    26],⟨areaIndex (1,7,9),true,(374617/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[355,
    354,
    43],⟨areaIndex (1,8,9),true,(30203/100000)⟩⟩,
    .regular ⟨.polynomial 35,[51,
    340,
    319],⟨areaIndex (2,4,8),true,(314513/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[52,
    18,
    315],⟨areaIndex (2,5,8),true,(377813/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[49,
    333,
    321],⟨areaIndex (3,4,8),true,(305011/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[50,
    53,
    317],⟨areaIndex (3,5,8),true,(40087/125000)⟩⟩,
    .regular ⟨.polynomial 39,[323,
    31,
    48],⟨areaIndex (4,6,8),true,(79661/250000)⟩⟩,
    .regular ⟨.polynomial 40,[319,
    20,
    49],⟨areaIndex (5,6,8),true,(22599/62500)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (5,6,8),true,(22599/62500)⟩,
    ⟨areaIndex (4,6,8),true,(79661/250000)⟩,
    ⟨areaIndex (3,5,8),true,(40087/125000)⟩,
    ⟨areaIndex (3,4,8),true,(305011/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377813/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314513/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(30203/100000)⟩,
    ⟨areaIndex (1,7,9),true,(374617/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 41,[320,
    20,
    49],⟨areaIndex (5,7,8),true,(77797/200000)⟩⟩,
    .regular ⟨.polynomial 0,[369,
    326,
    7],⟨areaIndex (1,4,9),false,(49741/100000)⟩⟩,
    .regular ⟨.polynomial 1,[366,
    322,
    8],⟨areaIndex (1,5,9),false,(601249/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    333,
    28,
    340,
    32],⟨areaIndex (0,4,9),true,(5/32)⟩⟩,
    .regular ⟨.polynomial 2,[386,
    52,
    12,
    357,
    379],⟨areaIndex (2,4,7),true,(22461/200000)⟩⟩,
    .regular ⟨.polynomial 3,[116,
    374,
    18,
    60,
    384],⟨areaIndex (1,2,8),true,(37443/250000)⟩⟩,
    .regular ⟨.polynomial 4,[388,
    34,
    13,
    359,
    347],⟨areaIndex (1,3,7),true,(10591/100000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    327,
    13,
    11,
    371],⟨areaIndex (2,8,9),true,(128517/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,8,9),true,(128517/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(10591/100000)⟩,
    ⟨areaIndex (1,2,8),true,(37443/250000)⟩,
    ⟨areaIndex (2,4,7),true,(22461/200000)⟩,
    ⟨areaIndex (0,4,9),true,(5/32)⟩,
    ⟨areaIndex (1,5,9),false,(601249/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(49741/100000)⟩,
    ⟨areaIndex (5,7,8),true,(77797/200000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 6,[17,
    338,
    32,
    345,
    6],⟨areaIndex (3,5,9),true,(54343/500000)⟩⟩,
    .regular ⟨.polynomial 7,[378,
    342,
    54,
    12,
    336],⟨areaIndex (1,3,8),true,(151513/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    335,
    379,
    347,
    348],⟨areaIndex (1,4,9),true,(97707/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    336,
    17,
    14,
    379],⟨areaIndex (3,8,9),true,(59507/500000)⟩⟩,
    .regular ⟨.polynomial 10,[383,
    338,
    20,
    342,
    10],⟨areaIndex (4,5,7),true,(98079/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[375,
    34,
    374,
    13,
    379],⟨areaIndex (6,8,9),true,(116031/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[21,
    334,
    20,
    34,
    11],⟨areaIndex (7,8,9),true,(6877/50000)⟩⟩,
    .regular ⟨.polynomial 14,[58,
    348,
    368,
    18,
    366],⟨areaIndex (3,4,7),true,(68977/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,7),true,(68977/500000)⟩,
    ⟨areaIndex (7,8,9),true,(6877/50000)⟩,
    ⟨areaIndex (6,8,9),true,(116031/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(98079/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(59507/500000)⟩,
    ⟨areaIndex (1,4,9),true,(97707/500000)⟩,
    ⟨areaIndex (1,3,8),true,(151513/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54343/500000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 15,[57,
    349,
    369,
    18,
    367],⟨areaIndex (3,5,7),true,(36261/250000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [29,
    389] ⟨areaIndex (1,2,3),true,(27859/250000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [25,
    107] ⟨areaIndex (1,7,8),true,(174521/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [20,
    357] ⟨areaIndex (3,4,6),true,(156537/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [25,
    358] ⟨areaIndex (2,3,4),true,(154507/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [21,
    356] ⟨areaIndex (3,5,6),true,(155461/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [26,
    357] ⟨areaIndex (2,3,5),true,(81219/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[426,
    368,
    49,
    425,
    40,
    53,
    14],⟨areaIndex (3,6,9),true,(138461/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,9),true,(138461/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(81219/500000)⟩,
    ⟨areaIndex (3,5,6),true,(155461/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(154507/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156537/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(174521/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(27859/250000)⟩,
    ⟨areaIndex (3,5,7),true,(36261/250000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[427,
    369,
    50,
    426,
    38,
    367,
    23],⟨areaIndex (6,7,8),true,(165359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[422,
    1,
    413,
    425,
    429,
    18,
    32],⟨areaIndex (1,6,7),true,(135561/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[420,
    61,
    416,
    53,
    44,
    29,
    359],⟨areaIndex (3,6,8),true,(157321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[410,
    372,
    78,
    65,
    35,
    22,
    14],⟨areaIndex (4,6,7),true,(72419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[411,
    373,
    79,
    66,
    35,
    60,
    48],⟨areaIndex (6,7,9),true,(7303/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[397,
    354,
    35,
    18,
    411,
    24,
    372],⟨areaIndex (2,7,9),true,(99533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[394,
    350,
    36,
    54,
    12,
    7,
    382],⟨areaIndex (2,3,9),true,(115771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[395,
    351,
    37,
    55,
    41,
    366],⟨areaIndex (3,5,9),false,(39207/125000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,5,9),false,(39207/125000)⟩,
    ⟨areaIndex (2,3,9),true,(115771/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99533/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(7303/50000)⟩,
    ⟨areaIndex (4,6,7),true,(72419/500000)⟩,
    ⟨areaIndex (3,6,8),true,(157321/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135561/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165359/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[396,
    352,
    38,
    56,
    25,
    15,
    365],⟨areaIndex (3,7,9),true,(54991/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[391,
    4,
    394,
    7,
    404,
    20,
    363],⟨areaIndex (4,5,6),true,(93623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[123,
    20,
    395,
    396,
    440,
    50,
    30],⟨areaIndex (0,4,6),true,(73093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[373,
    360,
    23,
    372,
    54,
    431,
    50],⟨areaIndex (0,5,9),true,(8101/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[374,
    361,
    24,
    373,
    46,
    407,
    401],⟨areaIndex (1,5,9),true,(256853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[375,
    362,
    25,
    374,
    27,
    405],⟨areaIndex (1,8,9),false,(546417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[376,
    363,
    26,
    375,
    15,
    387,
    42],⟨areaIndex (2,5,9),true,(78151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[377,
    364,
    27,
    376,
    17,
    5,
    39],⟨areaIndex (5,6,9),true,(38139/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,6,9),true,(38139/250000)⟩,
    ⟨areaIndex (2,5,9),true,(78151/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546417/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(256853/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(8101/40000)⟩,
    ⟨areaIndex (0,4,6),true,(73093/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93623/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(54991/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[378,
    365,
    28,
    377,
    23,
    27,
    39],⟨areaIndex (5,7,9),true,(79227/500000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    441,
    19],⟨areaIndex (0,3,5),true,(410399/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[442,
    431,
    15],⟨areaIndex (0,3,8),true,(343321/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[443,
    431,
    19],⟨areaIndex (0,3,9),true,(324461/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[430,
    40,
    369],⟨areaIndex (0,4,8),true,(1369/4000)⟩⟩,
    .regular ⟨.polynomial 25,[431,
    9,
    365],⟨areaIndex (0,5,8),true,(15541/40000)⟩⟩,
    .regular ⟨.polynomial 26,[436,
    435,
    21],⟨areaIndex (0,7,8),true,(351359/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[423,
    408,
    23],⟨areaIndex (1,3,9),true,(324461/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,3,9),true,(324461/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351359/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(15541/40000)⟩,
    ⟨areaIndex (0,4,8),true,(1369/4000)⟩,
    ⟨areaIndex (0,3,9),true,(324461/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343321/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(410399/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(79227/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 32,[166,
    22,
    20],⟨areaIndex (1,4,7),true,(21579/50000)⟩⟩,
    .regular ⟨.polynomial 33,[23,
    410,
    20],⟨areaIndex (1,7,9),true,(374621/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[412,
    411,
    36],⟨areaIndex (1,8,9),true,(302031/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[43,
    12,
    371],⟨areaIndex (2,5,8),true,(377819/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[40,
    389,
    377],⟨areaIndex (3,4,8),true,(152507/500000)⟩⟩,
    .regular ⟨.polynomial 38,[41,
    44,
    373],⟨areaIndex (3,5,8),true,(3207/10000)⟩⟩,
    .regular ⟨.polynomial 40,[374,
    14,
    40],⟨areaIndex (5,6,8),true,(361587/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[375,
    14,
    40],⟨areaIndex (5,7,8),true,(194497/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (5,7,8),true,(194497/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361587/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(3207/10000)⟩,
    ⟨areaIndex (3,4,8),true,(152507/500000)⟩,
    ⟨areaIndex (2,5,8),true,(377819/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302031/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374621/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(21579/50000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 0,[424,
    381,
    5],⟨areaIndex (1,4,9),false,(497409/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[421,
    377,
    6],⟨areaIndex (1,5,9),false,(18789/31250)⟩⟩,
    .regular ⟨.polynomial 42,[14,
    388,
    22,
    395,
    26],⟨areaIndex (0,4,9),true,(156253/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[441,
    43,
    10,
    412,
    434],⟨areaIndex (2,4,7),true,(56153/500000)⟩⟩,
    .regular ⟨.polynomial 3,[42,
    429,
    73,
    50,
    439],⟨areaIndex (1,2,8),true,(149773/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[443,
    28,
    11,
    414,
    402],⟨areaIndex (1,3,7),true,(105911/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    382,
    11,
    10,
    426],⟨areaIndex (2,8,9),true,(3213/25000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    393,
    26,
    400,
    6],⟨areaIndex (3,5,9),true,(108687/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,5,9),true,(108687/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(3213/25000)⟩,
    ⟨areaIndex (1,3,7),true,(105911/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149773/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(56153/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156253/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(18789/31250)⟩,
    ⟨areaIndex (1,4,9),false,(497409/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 7,[433,
    397,
    45,
    11,
    391],⟨areaIndex (1,3,8),true,(30303/200000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    390,
    14,
    12,
    433],⟨areaIndex (3,8,9),true,(23803/200000)⟩⟩,
    .regular ⟨.polynomial 10,[437,
    392,
    17,
    396,
    9],⟨areaIndex (4,5,7),true,(613/6250)⟩⟩,
    .regular ⟨.polynomial 11,[436,
    428,
    56,
    429,
    29],⟨areaIndex (1,4,6),true,(75591/500000)⟩⟩,
    .regular ⟨.polynomial 43,[433,
    429,
    31,
    430,
    30],⟨areaIndex (1,5,6),true,(161639/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[431,
    29,
    430,
    14,
    435],⟨areaIndex (6,8,9),true,(1813/15625)⟩⟩,
    .regular ⟨.polynomial 13,[20,
    390,
    19,
    29,
    12],⟨areaIndex (7,8,9),true,(137543/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[50,
    404,
    424,
    18,
    422],⟨areaIndex (3,4,7),true,(34489/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,7),true,(34489/250000)⟩,
    ⟨areaIndex (7,8,9),true,(137543/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(1813/15625)⟩,
    ⟨areaIndex (1,5,6),true,(161639/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75591/500000)⟩,
    ⟨areaIndex (4,5,7),true,(613/6250)⟩,
    ⟨areaIndex (3,8,9),true,(23803/200000)⟩,
    ⟨areaIndex (1,3,8),true,(30303/200000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 15,[49,
    405,
    425,
    18,
    423],⟨areaIndex (3,5,7),true,(72523/500000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    35] ⟨areaIndex (1,7,8),true,(174523/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    409] ⟨areaIndex (3,5,6),true,(77731/500000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    410] ⟨areaIndex (2,3,5),true,(162441/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[479,
    421,
    102,
    478,
    32,
    45,
    12],⟨areaIndex (3,6,9),true,(69231/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[480,
    422,
    103,
    479,
    30,
    420,
    21],⟨areaIndex (6,7,8),true,(2067/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[472,
    50,
    468,
    43,
    35,
    25,
    411],⟨areaIndex (3,6,8),true,(78661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[462,
    424,
    10,
    117,
    30,
    19,
    12],⟨areaIndex (4,6,7),true,(144839/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (4,6,7),true,(144839/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(78661/500000)⟩,
    ⟨areaIndex (6,7,8),true,(2067/12500)⟩,
    ⟨areaIndex (3,6,9),true,(69231/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162441/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(77731/500000)⟩,
    ⟨areaIndex (1,7,8),true,(174523/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(72523/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[463,
    425,
    11,
    118,
    30,
    50,
    39],⟨areaIndex (6,7,9),true,(73031/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[445,
    26,
    443,
    12,
    63,
    5,
    433],⟨areaIndex (2,3,6),true,(106173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[446,
    402,
    31,
    45,
    64,
    6,
    434],⟨areaIndex (2,3,9),true,(28943/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[45,
    13,
    444,
    445,
    489,
    38,
    24],⟨areaIndex (0,4,6),true,(146187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[46,
    14,
    445,
    446,
    489,
    38,
    48],⟨areaIndex (0,5,6),true,(161939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[423,
    410,
    19,
    422,
    43,
    481,
    39],⟨areaIndex (0,5,9),true,(101263/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[424,
    411,
    20,
    423,
    10,
    435,
    34],⟨areaIndex (2,5,9),true,(9769/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[425,
    412,
    21,
    424,
    12,
    53,
    32],⟨areaIndex (5,6,9),true,(152557/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,6,9),true,(152557/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(9769/62500)⟩,
    ⟨areaIndex (0,5,9),true,(101263/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161939/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146187/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(28943/250000)⟩,
    ⟨areaIndex (2,3,6),true,(106173/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(73031/500000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[426,
    413,
    22,
    425,
    15,
    21,
    32],⟨areaIndex (5,7,9),true,(158457/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[489,
    478,
    10],⟨areaIndex (0,3,8),true,(171661/500000)⟩⟩,
    .regular ⟨.polynomial 24,[490,
    478,
    13],⟨areaIndex (0,3,9),true,(162231/500000)⟩⟩,
    .regular ⟨.polynomial 45,[477,
    32,
    416],⟨areaIndex (0,4,8),true,(342253/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[478,
    6,
    412],⟨areaIndex (0,5,8),true,(194263/500000)⟩⟩,
    .regular ⟨.polynomial 26,[483,
    482,
    15],⟨areaIndex (0,7,8),true,(1098/3125)⟩⟩,
    .regular ⟨.polynomial 27,[26,
    132,
    442],⟨areaIndex (1,2,4),true,(74523/200000)⟩⟩,
    .regular ⟨.polynomial 29,[27,
    471,
    75],⟨areaIndex (1,3,4),true,(400719/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,3,4),true,(400719/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(74523/200000)⟩,
    ⟨areaIndex (0,7,8),true,(1098/3125)⟩,
    ⟨areaIndex (0,5,8),true,(194263/500000)⟩,
    ⟨areaIndex (0,4,8),true,(342253/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(162231/500000)⟩,
    ⟨areaIndex (0,3,8),true,(171661/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158457/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 30,[27,
    472,
    21],⟨areaIndex (1,3,5),true,(410101/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[473,
    458,
    20],⟨areaIndex (1,3,9),true,(162231/500000)⟩⟩,
    .regular ⟨.polynomial 32,[30,
    72,
    18],⟨areaIndex (1,4,7),true,(215791/500000)⟩⟩,
    .regular ⟨.polynomial 33,[73,
    460,
    18],⟨areaIndex (1,7,9),true,(374623/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[462,
    461,
    30],⟨areaIndex (1,8,9),true,(18877/62500)⟩⟩,
    .regular ⟨.polynomial 36,[38,
    14,
    421],⟨areaIndex (2,5,8),true,(11807/31250)⟩⟩,
    .regular ⟨.polynomial 37,[36,
    439,
    427],⟨areaIndex (3,4,8),true,(61003/200000)⟩⟩,
    .regular ⟨.polynomial 38,[37,
    39,
    423],⟨areaIndex (3,5,8),true,(160351/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,5,8),true,(160351/500000)⟩,
    ⟨areaIndex (3,4,8),true,(61003/200000)⟩,
    ⟨areaIndex (2,5,8),true,(11807/31250)⟩,
    ⟨areaIndex (1,8,9),true,(18877/62500)⟩,
    ⟨areaIndex (1,7,9),true,(374623/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(215791/500000)⟩,
    ⟨areaIndex (1,3,9),true,(162231/500000)⟩,
    ⟨areaIndex (1,3,5),true,(410101/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 40,[424,
    16,
    34],⟨areaIndex (5,6,8),true,(361589/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[425,
    16,
    34],⟨areaIndex (5,7,8),true,(389/1000)⟩⟩,
    .regular ⟨.polynomial 0,[474,
    431,
    5],⟨areaIndex (1,4,9),false,(7772/15625)⟩⟩,
    .regular ⟨.polynomial 1,[471,
    427,
    6],⟨areaIndex (1,5,9),false,(601247/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[490,
    36,
    9,
    461,
    483],⟨areaIndex (2,4,7),true,(112307/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[91,
    478,
    14,
    44,
    488],⟨areaIndex (1,2,8),true,(74887/500000)⟩⟩,
    .regular ⟨.polynomial 5,[0,
    430,
    9,
    8,
    474],⟨areaIndex (2,8,9),true,(64261/500000)⟩⟩,
    .regular ⟨.polynomial 6,[13,
    441,
    74,
    448,
    4],⟨areaIndex (3,5,9),true,(6793/62500)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,5,9),true,(6793/62500)⟩,
    ⟨areaIndex (2,8,9),true,(64261/500000)⟩,
    ⟨areaIndex (1,2,8),true,(74887/500000)⟩,
    ⟨areaIndex (2,4,7),true,(112307/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601247/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(7772/15625)⟩,
    ⟨areaIndex (5,7,8),true,(389/1000)⟩,
    ⟨areaIndex (5,6,8),true,(361589/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 7,[481,
    445,
    38,
    9,
    439],⟨areaIndex (1,3,8),true,(37879/250000)⟩⟩,
    .regular ⟨.polynomial 8,[17,
    438,
    482,
    450,
    451],⟨areaIndex (1,4,9),true,(39083/200000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    439,
    13,
    11,
    482],⟨areaIndex (3,8,9),true,(14877/125000)⟩⟩,
    .regular ⟨.polynomial 12,[477,
    27,
    476,
    10,
    481],⟨areaIndex (6,8,9),true,(116033/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[16,
    436,
    15,
    27,
    8],⟨areaIndex (7,8,9),true,(27509/200000)⟩⟩,
    .regular ⟨.polynomial 15,[41,
    450,
    470,
    13,
    468],⟨areaIndex (3,5,7),true,(18131/125000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [39,
    469] ⟨areaIndex (2,6,8),true,(109683/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [14,
    454] ⟨areaIndex (3,5,6),true,(155463/1000000)⟩]
def state54 : List Endpoint := [⟨areaIndex (3,5,6),true,(155463/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(109683/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(18131/125000)⟩,
    ⟨areaIndex (7,8,9),true,(27509/200000)⟩,
    ⟨areaIndex (6,8,9),true,(116033/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(14877/125000)⟩,
    ⟨areaIndex (1,4,9),true,(39083/200000)⟩,
    ⟨areaIndex (1,3,8),true,(37879/250000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    455] ⟨areaIndex (2,3,5),true,(162443/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[524,
    466,
    36,
    523,
    30,
    38,
    9],⟨areaIndex (3,6,9),true,(138463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[525,
    467,
    37,
    524,
    28,
    465,
    16],⟨areaIndex (6,7,8),true,(165361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[520,
    1,
    511,
    523,
    527,
    61,
    23],⟨areaIndex (1,6,7),true,(67781/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[518,
    44,
    514,
    40,
    34,
    21,
    457],⟨areaIndex (3,6,8),true,(157323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[508,
    470,
    56,
    163,
    26,
    16,
    58],⟨areaIndex (4,6,7),true,(3621/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[503,
    6,
    57,
    502,
    12,
    463,
    456],⟨areaIndex (4,6,9),true,(21923/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[495,
    452,
    26,
    13,
    509,
    18,
    470],⟨areaIndex (2,7,9),true,(49767/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,7,9),true,(49767/500000)⟩,
    ⟨areaIndex (4,6,9),true,(21923/200000)⟩,
    ⟨areaIndex (4,6,7),true,(3621/25000)⟩,
    ⟨areaIndex (3,6,8),true,(157323/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67781/500000)⟩,
    ⟨areaIndex (6,7,8),true,(165361/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138463/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162443/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[492,
    448,
    27,
    91,
    66,
    10,
    461],⟨areaIndex (3,7,9),true,(3437/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[91,
    13,
    490,
    491,
    535,
    37,
    70],⟨areaIndex (0,4,6),true,(36547/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[468,
    455,
    15,
    467,
    33,
    501,
    495],⟨areaIndex (1,5,9),true,(128427/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[469,
    456,
    16,
    468,
    10,
    480,
    29],⟨areaIndex (2,5,9),true,(31261/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[470,
    457,
    17,
    469,
    50,
    480,
    13],⟨areaIndex (2,6,9),true,(19667/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[471,
    458,
    18,
    470,
    15,
    66,
    27],⟨areaIndex (5,7,9),true,(79229/500000)⟩⟩,
    .regular ⟨.polynomial 22,[49,
    534,
    14],⟨areaIndex (0,3,5),true,(205201/500000)⟩⟩,
    .regular ⟨.polynomial 23,[535,
    524,
    10],⟨areaIndex (0,3,8),true,(343323/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,3,8),true,(343323/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(205201/500000)⟩,
    ⟨areaIndex (5,7,9),true,(79229/500000)⟩,
    ⟨areaIndex (2,6,9),true,(19667/200000)⟩,
    ⟨areaIndex (2,5,9),true,(31261/200000)⟩,
    ⟨areaIndex (1,5,9),true,(128427/500000)⟩,
    ⟨areaIndex (0,4,6),true,(36547/250000)⟩,
    ⟨areaIndex (3,7,9),true,(3437/31250)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 24,[536,
    524,
    14],⟨areaIndex (0,3,9),true,(324463/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[527,
    526,
    14],⟨areaIndex (0,7,8),true,(351361/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[176,
    499,
    5],⟨areaIndex (1,2,9),true,(39971/125000)⟩⟩,
    .regular ⟨.polynomial 30,[70,
    515,
    19],⟨areaIndex (1,3,5),true,(205051/500000)⟩⟩,
    .regular ⟨.polynomial 32,[72,
    16,
    14],⟨areaIndex (1,4,7),true,(13487/31250)⟩⟩,
    .regular ⟨.polynomial 33,[17,
    502,
    60],⟨areaIndex (1,7,9),true,(11707/31250)⟩⟩,
    .regular ⟨.polynomial 34,[504,
    503,
    26],⟨areaIndex (1,8,9),true,(302033/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[32,
    11,
    463],⟨areaIndex (2,5,8),true,(377827/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,5,8),true,(377827/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302033/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(11707/31250)⟩,
    ⟨areaIndex (1,4,7),true,(13487/31250)⟩,
    ⟨areaIndex (1,3,5),true,(205051/500000)⟩,
    ⟨areaIndex (1,2,9),true,(39971/125000)⟩,
    ⟨areaIndex (0,7,8),true,(351361/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324463/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 37,[29,
    481,
    469],⟨areaIndex (3,4,8),true,(38127/125000)⟩⟩,
    .regular ⟨.polynomial 38,[30,
    33,
    465],⟨areaIndex (3,5,8),true,(5011/15625)⟩⟩,
    .regular ⟨.polynomial 39,[471,
    19,
    30],⟨areaIndex (4,6,8),true,(39831/125000)⟩⟩,
    .regular ⟨.polynomial 40,[467,
    59,
    31],⟨areaIndex (5,6,8),true,(36159/100000)⟩⟩,
    .regular ⟨.polynomial 41,[468,
    14,
    31],⟨areaIndex (5,7,8),true,(389003/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[517,
    474,
    6],⟨areaIndex (1,4,9),false,(497407/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[514,
    470,
    7],⟨areaIndex (1,5,9),false,(300623/500000)⟩⟩,
    .regular ⟨.polynomial 3,[133,
    520,
    56,
    38,
    530],⟨areaIndex (1,2,8),true,(5991/40000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,2,8),true,(5991/40000)⟩,
    ⟨areaIndex (1,5,9),false,(300623/500000)⟩,
    ⟨areaIndex (1,4,9),false,(497407/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389003/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(36159/100000)⟩,
    ⟨areaIndex (4,6,8),true,(39831/125000)⟩,
    ⟨areaIndex (3,5,8),true,(5011/15625)⟩,
    ⟨areaIndex (3,4,8),true,(38127/125000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 5,[0,
    472,
    9,
    8,
    516],⟨areaIndex (2,8,9),true,(128523/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[40,
    478,
    10,
    8,
    521],⟨areaIndex (3,8,9),true,(119017/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[525,
    480,
    13,
    484,
    4],⟨areaIndex (4,5,7),true,(98081/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[34,
    488,
    508,
    9,
    506],⟨areaIndex (3,5,7),true,(145049/1000000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [14,
    118] ⟨areaIndex (1,7,8),true,(6981/40000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [10,
    495] ⟨areaIndex (3,4,6),true,(156539/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [14,
    493] ⟨areaIndex (2,3,5),true,(40611/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[562,
    504,
    74,
    561,
    21,
    502,
    10],⟨areaIndex (6,7,8),true,(82681/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8),true,(82681/500000)⟩,
    ⟨areaIndex (2,3,5),true,(40611/250000)⟩,
    ⟨areaIndex (3,4,6),true,(156539/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(6981/40000)⟩,
    ⟨areaIndex (3,5,7),true,(145049/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(98081/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(119017/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128523/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[543,
    505,
    91,
    198,
    19,
    51,
    5],⟨areaIndex (4,6,7),true,(144841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[544,
    506,
    92,
    199,
    19,
    33,
    27],⟨areaIndex (6,7,9),true,(146063/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[526,
    482,
    19,
    31,
    22,
    497],⟨areaIndex (3,5,9),false,(156827/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[501,
    488,
    9,
    500,
    4,
    512,
    19],⟨areaIndex (2,5,9),true,(78153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[502,
    489,
    10,
    501,
    8,
    9,
    15],⟨areaIndex (5,7,9),true,(7923/50000)⟩⟩,
    .regular ⟨.polynomial 26,[555,
    554,
    5],⟨areaIndex (0,7,8),true,(175681/500000)⟩⟩,
    .regular ⟨.polynomial 29,[98,
    542,
    8],⟨areaIndex (1,3,4),true,(400721/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[99,
    43,
    6],⟨areaIndex (1,4,7),true,(86317/200000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (1,4,7),true,(86317/200000)⟩,
    ⟨areaIndex (1,3,4),true,(400721/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(175681/500000)⟩,
    ⟨areaIndex (5,7,9),true,(7923/50000)⟩,
    ⟨areaIndex (2,5,9),true,(78153/500000)⟩,
    ⟨areaIndex (3,5,9),false,(156827/500000)⟩,
    ⟨areaIndex (6,7,9),true,(146063/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144841/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 33,[44,
    529,
    6],⟨areaIndex (1,7,9),true,(2997/8000)⟩⟩,
    .regular ⟨.polynomial 36,[16,
    5,
    489],⟨areaIndex (2,5,8),true,(377829/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[16,
    507,
    495],⟨areaIndex (3,4,8),true,(305017/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[17,
    59,
    491],⟨areaIndex (3,5,8),true,(64141/200000)⟩⟩,
    .regular ⟨.polynomial 5,[20,
    492,
    29,
    2,
    536],⟨areaIndex (2,8,9),true,(32131/250000)⟩⟩,
    .regular ⟨.polynomial 7,[542,
    506,
    16,
    2,
    500],⟨areaIndex (1,3,8),true,(151517/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[5,
    494,
    31,
    9,
    23],⟨areaIndex (7,8,9),true,(34387/250000)⟩⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    510] ⟨areaIndex (2,3,5),true,(32489/200000)⟩]
def state61 : List Endpoint := [⟨areaIndex (2,3,5),true,(32489/200000)⟩,
    ⟨areaIndex (7,8,9),true,(34387/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151517/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(32131/250000)⟩,
    ⟨areaIndex (3,5,8),true,(64141/200000)⟩,
    ⟨areaIndex (3,4,8),true,(305017/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377829/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(2997/8000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[570,
    15,
    566,
    46,
    40,
    5,
    509],⟨areaIndex (3,6,8),true,(39331/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[560,
    522,
    108,
    215,
    8,
    49,
    12],⟨areaIndex (6,7,9),true,(9129/62500)⟩⟩,
    .regular ⟨.polynomial 23,[578,
    567,
    1],⟨areaIndex (0,3,8),true,(85831/250000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    540,
    1],⟨areaIndex (1,7,9),true,(187313/500000)⟩⟩,
    .regular ⟨.polynomial 35,[7,
    526,
    505],⟨areaIndex (2,4,8),true,(78631/250000)⟩⟩,
    .regular ⟨.polynomial 36,[8,
    17,
    501],⟨areaIndex (2,5,8),true,(37783/100000)⟩⟩,
    .regular ⟨.polynomial 41,[502,
    17,
    7],⟨areaIndex (5,7,8),true,(24313/62500)⟩⟩,
    .regular ⟨.polynomial 15,[7,
    516,
    536,
    11,
    534],⟨areaIndex (3,5,7),true,(2901/20000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,5,7),true,(2901/20000)⟩,
    ⟨areaIndex (5,7,8),true,(24313/62500)⟩,
    ⟨areaIndex (2,5,8),true,(37783/100000)⟩,
    ⟨areaIndex (2,4,8),true,(78631/250000)⟩,
    ⟨areaIndex (1,7,9),true,(187313/500000)⟩,
    ⟨areaIndex (0,3,8),true,(85831/250000)⟩,
    ⟨areaIndex (6,7,9),true,(9129/62500)⟩,
    ⟨areaIndex (3,6,8),true,(39331/250000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [4,
    146] ⟨areaIndex (1,7,8),true,(87263/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    523] ⟨areaIndex (2,3,4),true,(154513/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [4,
    521] ⟨areaIndex (2,3,5),true,(81223/500000)⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[551,
    507,
    44,
    56,
    169,
    0,
    539],⟨areaIndex (2,3,9),true,(57887/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[526,
    513,
    34,
    525,
    1,
    537,
    6],⟨areaIndex (2,5,9),true,(156307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[527,
    514,
    35,
    526,
    5,
    34,
    6],⟨areaIndex (5,7,9),true,(158461/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[17,
    1,
    510],⟨areaIndex (2,5,8),true,(377831/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[511,
    1,
    16],⟨areaIndex (5,7,8),true,(389009/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (5,7,8),true,(389009/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377831/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158461/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156307/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57887/500000)⟩,
    ⟨areaIndex (2,3,5),true,(81223/500000)⟩,
    ⟨areaIndex (2,3,4),true,(154513/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(87263/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 14,[6,
    525,
    545,
    21,
    543],⟨areaIndex (3,4,7),true,(137959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[596,
    538,
    108,
    595,
    56,
    5,
    81],⟨areaIndex (3,6,9),true,(4327/31250)⟩⟩,
    .regular ⟨.polynomial 24,[594,
    582,
    0],⟨areaIndex (0,3,9),true,(20279/62500)⟩⟩,
    .regular ⟨.polynomial 31,[571,
    556,
    1],⟨areaIndex (1,3,9),true,(20279/62500)⟩⟩,
    .regular ⟨.polynomial 42,[1,
    526,
    110,
    533,
    33],⟨areaIndex (0,4,9),true,(31251/200000)⟩⟩,
    .regular ⟨.polynomial 45,[583,
    0,
    522],⟨areaIndex (0,4,8),true,(68451/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[160,
    82,
    559,
    560,
    604,
    0,
    1],⟨areaIndex (0,4,6),true,(146189/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,4,6),true,(146189/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68451/200000)⟩,
    ⟨areaIndex (0,4,9),true,(31251/200000)⟩,
    ⟨areaIndex (1,3,9),true,(20279/62500)⟩,
    ⟨areaIndex (0,3,9),true,(20279/62500)⟩,
    ⟨areaIndex (3,6,9),true,(4327/31250)⟩,
    ⟨areaIndex (3,4,7),true,(137959/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def bounds : List Endpoint := state64

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage48Coordinates.final_holds S ht hg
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
  exact h65

theorem bound750 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(27859/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound777 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,5,6),true,(93623/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound831 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,6),true,(75591/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound832 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(161639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound861 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(161939/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound869 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(152557/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound882 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(194263/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound885 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(74523/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound931 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(49767/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound939 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(3437/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound944 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(128427/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound952 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(205201/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound957 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(39971/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound959 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(205051/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound964 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(302033/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound969 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(39831/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound971 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(36159/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1009 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(175681/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1011 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(400721/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1012 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(86317/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1016 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(305017/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1017 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(64141/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1023 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(151517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1029 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(85831/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1031 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(187313/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1032 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(78631/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1038 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(87263/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1039 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(154513/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1040 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(81223/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1041 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(57887/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1043 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(158461/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1045 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(377831/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1046 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(389009/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1047 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(137959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1050 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(20279/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1051 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(20279/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1053 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(68451/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1054 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(146189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Areas
